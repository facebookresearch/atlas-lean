/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.Linearizability
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Herlihy-Wing locality, composition direction

The converse of the projection direction proved in
`CSLibExt.Computability.Distributed.Linearizability`: a well-formed history
whose projection onto every object is linearizable is itself linearizable.
Together the two directions characterize linearizability of a history by
linearizability of its per-object projections. The characterization assumes the empty trace is
legal for every object (`spec o []`), which the projection direction needs (projecting to
another object can yield the empty history); the composition direction
(`linearizable_of_forall_proj`) does not require it.

## Main results

* `rtBefore`: real-time precedence between two completed operations.
* `linearizable_of_forall_proj`: Herlihy-Wing locality, composition direction.
* `linearizable_iff_forall_proj`: a well-formed history is linearizable if and only if every
  per-object projection is, provided the empty trace is legal for every object.

## References

* M. P. Herlihy and J. M. Wing, *Linearizability: a correctness condition for
  concurrent objects*, ACM Transactions on Programming Languages and Systems
  12(3) (1990), 463–492.
-/

@[expose] public section

namespace Cslib.Distributed.Linearizability

/-- Real-time precedence: a responds before b is invoked. -/
def rtBefore (a b : OpRec) : Prop := a.hi < b.lo

/-- Strict list order: `a` occurs before `b` in `l`. -/
private def _ll_before (a b : OpRec) (l : List OpRec) : Prop :=
  ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
    i < j ∧ l[i] = a ∧ l[j] = b

private theorem _ll_getElem_inj_of_nodup {l : List OpRec} (h : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (heq : l[i] = l[j]) : i = j := by
  rw [List.Nodup, List.pairwise_iff_getElem] at h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (h i j hi hj hlt)
  · rfl
  · exact absurd heq.symm (h j i hj hi hgt)

private theorem _ll_before_trans {l : List OpRec} (h : l.Nodup)
    {a b c : OpRec} (hab : _ll_before a b l) (hbc : _ll_before b c l) :
    _ll_before a c l := by
  obtain ⟨i, j, hi, hj, hlt, rfl, rfl⟩ := hab
  obtain ⟨k, m, hk, hm, hlt2, hkb, hmc⟩ := hbc
  have hjk : j = k := _ll_getElem_inj_of_nodup h hj hk hkb.symm
  subst hjk
  exact ⟨i, m, hi, hm, lt_trans hlt hlt2, rfl, hmc⟩

private theorem _ll_before_irrefl {l : List OpRec} (h : l.Nodup)
    {a : OpRec} : ¬ _ll_before a a l := by
  rintro ⟨i, j, hi, hj, hlt, hai, haj⟩
  have heq : i = j := _ll_getElem_inj_of_nodup h hi hj (hai.trans haj.symm)
  omega

private theorem _ll_before_ne {l : List OpRec} (h : l.Nodup)
    {a b : OpRec} (hab : _ll_before a b l) : a ≠ b := by
  rintro rfl
  exact _ll_before_irrefl h hab

private theorem _ll_before_mem_left {a b : OpRec} {l : List OpRec}
    (hab : _ll_before a b l) : a ∈ l := by
  obtain ⟨i, j, hi, hj, hlt, rfl, rfl⟩ := hab
  exact List.getElem_mem hi

private theorem _ll_before_mem_right {a b : OpRec} {l : List OpRec}
    (hab : _ll_before a b l) : b ∈ l := by
  obtain ⟨i, j, hi, hj, hlt, rfl, rfl⟩ := hab
  exact List.getElem_mem hj

private theorem _ll_mem_split {a : OpRec} {l : List OpRec}
    (h : a ∈ l) : ∃ s t, l = s ++ a :: t := by
  induction l with
  | nil => simp at h
  | cons c rest ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact ⟨[], rest, rfl⟩
    · obtain ⟨s, t, rfl⟩ := ih hmem
      exact ⟨c :: s, t, rfl⟩

private theorem _ll_Hnodup {H : List OpRec} (hwf : WellFormed H) :
    H.Nodup := by
  induction H with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    unfold WellFormed eventPositions at hwf
    rw [List.flatMap_cons] at hwf
    simp only [List.cons_append, List.nil_append, List.nodup_cons] at hwf
    obtain ⟨hlo, hhi, htwf⟩ := hwf
    rw [List.nodup_cons]
    refine ⟨?_, ih htwf⟩
    intro ha
    have hmem : a.lo ∈ t.flatMap (fun r => [r.lo, r.hi]) :=
      List.mem_flatMap.mpr ⟨a, ha, by simp⟩
    exact hlo (List.mem_cons_of_mem _ hmem)

private theorem _ll_pos_ne {H : List OpRec} (hwf : WellFormed H)
    {x y : OpRec} (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y) :
    y.hi ≠ x.lo := by
  revert hx hy hne
  induction H with
  | nil =>
    intro hx hy hne
    simp at hx
  | cons a t ih =>
    intro hx hy hne
    unfold WellFormed eventPositions at hwf
    rw [List.flatMap_cons] at hwf
    simp only [List.cons_append, List.nil_append, List.nodup_cons] at hwf
    obtain ⟨hlo, hhi, htwf⟩ := hwf
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hxt
    · rcases hy with rfl | hyt
      · exact absurd rfl hne
      · have hmem : y.hi ∈ t.flatMap (fun r => [r.lo, r.hi]) :=
          List.mem_flatMap.mpr ⟨y, hyt, by simp⟩
        intro hcon
        exact hlo (hcon ▸ List.mem_cons_of_mem _ hmem)
    · rcases hy with rfl | hyt
      · have hmem : x.lo ∈ t.flatMap (fun r => [r.lo, r.hi]) :=
          List.mem_flatMap.mpr ⟨x, hxt, by simp⟩
        intro hcon
        exact hhi (hcon ▸ hmem)
      · exact ih htwf hxt hyt hne

/-- Precedence: real-time order plus per-object linearization order. -/
private def _ll_prec (H : List OpRec) (L : ℕ → List OpRec)
    (a b : OpRec) : Prop :=
  a ∈ H ∧ b ∈ H ∧
    (rtBefore a b ∨ (a.obj = b.obj ∧ _ll_before a b (L a.obj)))

/-- Same-object order facts between endpoints of an object-only run. -/
private def _ll_ORunFacts (H : List OpRec) (L : ℕ → List OpRec)
    (p q : OpRec) : Prop :=
  p.obj = q.obj ∧ p ∈ H ∧ q ∈ H ∧ (p = q ∨ _ll_before p q (L p.obj))

/-- A real-time step with membership. -/
private def _ll_RStep (H : List OpRec) (p q : OpRec) : Prop :=
  p ∈ H ∧ q ∈ H ∧ rtBefore p q

/-- Endpoints of an object-only path. -/
private def _ll_AEnd (L : ℕ → List OpRec) (x y : OpRec) : Prop :=
  x.obj = y.obj ∧ _ll_before x y (L x.obj)

/-- A path with real-time links: `us[i] →R vs[i]`, joined by object runs. -/
private def _ll_RChain (H : List OpRec) (L : ℕ → List OpRec)
    (us vs : List OpRec) (x y : OpRec) : Prop :=
  us.length = vs.length ∧ 1 ≤ us.length ∧
  (∀ (i : ℕ) (hi : i < us.length) (hj : i < vs.length),
    _ll_RStep H (us[i]'hi) (vs[i]'hj)) ∧
  (∀ (i : ℕ) (hi : i + 1 < us.length) (_hj : i + 1 < vs.length)
    (hk : i < vs.length),
    _ll_ORunFacts H L (vs[i]'hk) (us[i + 1]'hi)) ∧
  (∀ (h0 : 0 < us.length), _ll_ORunFacts H L x (us[0]'h0)) ∧
  (∀ (_hl : 0 < vs.length) (hl' : vs.length - 1 < vs.length),
    _ll_ORunFacts H L (vs[vs.length - 1]'hl') y)

private theorem _ll_transgen_mem {H : List OpRec} {L : ℕ → List OpRec}
    {x y : OpRec} (h : Relation.TransGen (_ll_prec H L) x y) :
    x ∈ H ∧ y ∈ H := by
  induction h with
  | single s => exact ⟨s.1, s.2.1⟩
  | tail h' t ih => exact ⟨ih.1, t.2.1⟩

private theorem _ll_orun_refl {H : List OpRec} {L : ℕ → List OpRec}
    {p : OpRec} (hp : p ∈ H) : _ll_ORunFacts H L p p :=
  ⟨rfl, hp, hp, Or.inl rfl⟩

private theorem _ll_orun_concat {H : List OpRec} {L : ℕ → List OpRec}
    (hLn : ∀ o, (L o).Nodup) {p q r : OpRec}
    (hpq : _ll_ORunFacts H L p q) (hqr : _ll_ORunFacts H L q r) :
    _ll_ORunFacts H L p r := by
  obtain ⟨hobj1, hpH, hqH, hbef1⟩ := hpq
  obtain ⟨hobj2, _, hrH, hbef2⟩ := hqr
  refine ⟨hobj1.trans hobj2, hpH, hrH, ?_⟩
  rcases hbef1 with rfl | hbef1
  · rcases hbef2 with rfl | hbef2
    · exact Or.inl rfl
    · exact Or.inr hbef2
  · rcases hbef2 with rfl | hbef2
    · exact Or.inr hbef1
    · right
      have hL : L p.obj = L q.obj := by rw [hobj1]
      have hbef2' : _ll_before q r (L p.obj) := by
        rw [← hL] at hbef2
        exact hbef2
      exact _ll_before_trans (hLn p.obj) hbef1 hbef2'

/-- Same-object order implies `lo < hi` across (needs `RespectsRT`). -/
private theorem _ll_obj_before_lo_hi {H : List OpRec} {L : ℕ → List OpRec}
    {x y : OpRec} (hRT : RespectsRT (L x.obj))
    (hwf : WellFormed H) (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y)
    (hbef : _ll_before x y (L x.obj)) : x.lo < y.hi := by
  have hRTi := (respectsRT_iff (L x.obj)).mp hRT
  obtain ⟨i, j, hi, hj, hlt, hi_eq, hj_eq⟩ := hbef
  rcases lt_trichotomy y.hi x.lo with h1 | h1 | h1
  · have h34 : ((L x.obj)[j]'hj).hi < ((L x.obj)[i]'hi).lo := by
      rw [hj_eq, hi_eq]
      exact h1
    have hji := hRTi j i hj hi h34
    omega
  · exact absurd h1 (_ll_pos_ne hwf hx hy hne)
  · exact h1

private theorem _ll_orun_lo_hi {H : List OpRec} {L : ℕ → List OpRec}
    (hRT : ∀ o, RespectsRT (L o)) (hLn : ∀ o, (L o).Nodup)
    (hwf : WellFormed H) {p q : OpRec}
    (h : _ll_ORunFacts H L p q) : p.lo < q.hi := by
  obtain ⟨hobj, hpH, hqH, hbef⟩ := h
  rcases hbef with rfl | hbef
  · exact p.lo_lt_hi
  · exact _ll_obj_before_lo_hi (hRT p.obj) hwf hpH hqH
      (_ll_before_ne (hLn p.obj) hbef) hbef

private theorem _ll_chain_le {us : List OpRec} {f : OpRec → ℕ}
    (hstep : ∀ (i : ℕ) (h : i + 1 < us.length),
      f (us[i]'(by omega)) < f (us[i + 1]'h))
    {j : ℕ} (hj : j < us.length) {h0 : 0 < us.length} :
    f (us[0]'h0) ≤ f (us[j]'hj) := by
  induction j with
  | zero => exact le_rfl
  | succ k ih =>
    have hk : k < us.length := by omega
    have h1 := ih hk
    have h2 := hstep k hj
    exact le_of_lt (lt_of_le_of_lt h1 h2)

private theorem _ll_append_left_get {as bs : List OpRec} {i : ℕ}
    (h : i < as.length) (h' : i < (as ++ bs).length) :
    (as ++ bs)[i]'h' = as[i]'h :=
  List.getElem_append_left h

private theorem _ll_append_get_last {l : List OpRec} {a : OpRec}
    (h : l.length < (l ++ [a]).length) : (l ++ [a])[l.length]'h = a := by
  rw [List.getElem_append_right (le_refl _)]
  have h0 : l.length - l.length = 0 := by omega
  simp only [h0]
  exact List.getElem_cons_zero a [] _

private theorem _ll_orun_extend_O {H : List OpRec} {L : ℕ → List OpRec}
    (hLn : ∀ o, (L o).Nodup) {p m z : OpRec}
    (hpm : _ll_ORunFacts H L p m) (hzH : z ∈ H)
    (hobj : m.obj = z.obj) (hbef : _ll_before m z (L m.obj)) :
    _ll_ORunFacts H L p z := by
  obtain ⟨hobj1, hpH, hmH, hbef1⟩ := hpm
  refine ⟨hobj1.trans hobj, hpH, hzH, ?_⟩
  rcases hbef1 with rfl | hbef1
  · exact Or.inr hbef
  · right
    have hL : L p.obj = L m.obj := by rw [hobj1]
    have hbef' : _ll_before m z (L p.obj) := by
      rw [← hL] at hbef
      exact hbef
    exact _ll_before_trans (hLn p.obj) hbef1 hbef'

/-- Every precedence path is object-only or has a real-time link. -/
private theorem _ll_path_cases {H : List OpRec} {L : ℕ → List OpRec}
    (_hRT : ∀ o, RespectsRT (L o)) (hLn : ∀ o, (L o).Nodup)
    (_hwf : WellFormed H)
    {x y : OpRec} (h : Relation.TransGen (_ll_prec H L) x y) :
    _ll_AEnd L x y ∨ ∃ us vs, _ll_RChain H L us vs x y := by
  induction h with
  | single s =>
    rename_i z
    obtain ⟨hxH, hzH, hR | hO⟩ := s
    · right
      refine ⟨[x], [z], rfl, by simp, ?_, ?_, ?_, ?_⟩
      · intro i hi hj
        have h1 : ([x]).length = 1 := rfl
        have hi0 : i = 0 := by omega
        subst hi0
        show _ll_RStep H x z
        exact ⟨hxH, hzH, hR⟩
      · intro i hi hj hk
        have h1 : ([x]).length = 1 := rfl
        omega
      · intro h0
        show _ll_ORunFacts H L x x
        exact _ll_orun_refl hxH
      · intro hl hl'
        show _ll_ORunFacts H L z z
        exact _ll_orun_refl hzH
    · left
      obtain ⟨hobj, hbef⟩ := hO
      exact ⟨hobj, hbef⟩
  | tail h' t ih =>
    rename_i m z
    obtain ⟨hmH, hzH, htR | htO⟩ := t
    · -- last step is real-time
      rcases ih with hA | hR
      · -- object-only prefix: start a new chain
        obtain ⟨hobj1, hbef1⟩ := hA
        right
        have hxH : x ∈ H := (_ll_transgen_mem h').1
        have horun : _ll_ORunFacts H L x m :=
          ⟨hobj1, hxH, hmH, Or.inr hbef1⟩
        refine ⟨[m], [z], rfl, by simp, ?_, ?_, ?_, ?_⟩
        · intro i hi hj
          have h1 : ([m]).length = 1 := rfl
          have hi0 : i = 0 := by omega
          subst hi0
          show _ll_RStep H m z
          exact ⟨hmH, hzH, htR⟩
        · intro i hi hj hk
          have h1 : ([m]).length = 1 := rfl
          omega
        · intro h0
          show _ll_ORunFacts H L x m
          exact horun
        · intro hl hl'
          show _ll_ORunFacts H L z z
          exact _ll_orun_refl hzH
      · -- extend the chain with a new real-time link
        obtain ⟨us, vs, hlen, hlen1, hRfacts, hOfacts, hfirst, hlast⟩ := hR
        right
        refine ⟨us ++ [m], vs ++ [z], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [List.length_append, hlen]
        · have hLu : (us ++ [m]).length = us.length + 1 := by
            simp [List.length_append]
          omega
        · intro i hi hj
          have hLu : (us ++ [m]).length = us.length + 1 := by
            simp [List.length_append]
          have hLv : (vs ++ [z]).length = vs.length + 1 := by
            simp [List.length_append]
          have hle : i ≤ us.length := by omega
          rcases lt_or_eq_of_le hle with hlt | rfl
          · have hj' : i < vs.length := by omega
            have hR := hRfacts i hlt hj'
            have e1 : (us ++ [m])[i]'hi = (us[i]'hlt) :=
              _ll_append_left_get hlt hi
            have e2 : (vs ++ [z])[i]'hj = (vs[i]'hj') :=
              _ll_append_left_get hj' hj
            rw [e1, e2]
            exact hR
          · have e1 : (us ++ [m])[us.length]'hi = m :=
              _ll_append_get_last hi
            have e2 : (vs ++ [z])[us.length]'hj = z := by
              simp only [hlen]
              exact _ll_append_get_last _
            rw [e1, e2]
            exact ⟨hmH, hzH, htR⟩
        · intro i hi hj hk
          have hLu : (us ++ [m]).length = us.length + 1 := by
            simp [List.length_append]
          have hLv : (vs ++ [z]).length = vs.length + 1 := by
            simp [List.length_append]
          have hle : i + 1 ≤ us.length := by omega
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hj' : i + 1 < vs.length := by omega
            have hk' : i < vs.length := by omega
            have hO := hOfacts i hlt hj' hk'
            have e1 : (vs ++ [z])[i]'hk = (vs[i]'hk') :=
              _ll_append_left_get hk' hk
            have e2 : (us ++ [m])[i + 1]'hi = (us[i + 1]'hlt) :=
              _ll_append_left_get hlt hi
            rw [e1, e2]
            exact hO
          · have hL := hlast (show 0 < vs.length by omega)
              (show vs.length - 1 < vs.length by omega)
            have hii : i = vs.length - 1 := by omega
            subst hii
            have e1 : (vs ++ [z])[vs.length - 1]'hk =
                (vs[vs.length - 1]'(by omega)) :=
              _ll_append_left_get (by omega) hk
            have e2 : (us ++ [m])[vs.length - 1 + 1]'hi = m := by
              simp only [heq]
              exact _ll_append_get_last _
            rw [e1, e2]
            exact hL
        · intro h0
          have hLu : (us ++ [m]).length = us.length + 1 := by
            simp [List.length_append]
          have h0' : 0 < us.length := by omega
          have hF := hfirst h0'
          have e1 : (us ++ [m])[0]'h0 = (us[0]'h0') :=
            _ll_append_left_get h0' h0
          rw [e1]
          exact hF
        · intro hl hl'
          have hLlen : (vs ++ [z]).length = vs.length + 1 := by
            simp [List.length_append]
          have e1 : (vs ++ [z])[(vs ++ [z]).length - 1]'hl' = z := by
            have heq0 : (vs ++ [z]).length - 1 = vs.length := by omega
            simp only [heq0]
            exact _ll_append_get_last _
          rw [e1]
          exact _ll_orun_refl hzH
    · -- last step is same-object
      obtain ⟨hobj2, hbef2⟩ := htO
      rcases ih with hA | hR
      · left
        obtain ⟨hobj1, hbef1⟩ := hA
        refine ⟨hobj1.trans hobj2, ?_⟩
        have hL : L x.obj = L m.obj := by rw [hobj1]
        have hbef2' : _ll_before m z (L x.obj) := by
          rw [← hL] at hbef2
          exact hbef2
        exact _ll_before_trans (hLn x.obj) hbef1 hbef2'
      · right
        obtain ⟨us, vs, hlen, hlen1, hRfacts, hOfacts, hfirst, hlast⟩ := hR
        refine ⟨us, vs, hlen, hlen1, hRfacts, hOfacts, hfirst, ?_⟩
        intro hl hl'
        exact _ll_orun_extend_O hLn (hlast hl hl') hzH hobj2 hbef2

/-- Precedence is acyclic: response positions rise around any real-time link. -/
private theorem _ll_acyclic {H : List OpRec} {L : ℕ → List OpRec}
    (hRT : ∀ o, RespectsRT (L o)) (hLn : ∀ o, (L o).Nodup)
    (hwf : WellFormed H) {a : OpRec} :
    ¬ Relation.TransGen (_ll_prec H L) a a := by
  intro h
  rcases _ll_path_cases hRT hLn hwf h with hA | ⟨us, vs, hchain⟩
  · obtain ⟨hobj, hbef⟩ := hA
    exact _ll_before_irrefl (hLn a.obj) hbef
  · obtain ⟨hlen, hlen1, hRfacts, hOfacts, hfirst, hlast⟩ := hchain
    have hlen' : vs.length = us.length := hlen.symm
    simp only [hlen'] at hRfacts hOfacts hlast
    have hstep : ∀ (i : ℕ) (h : i + 1 < us.length),
        ((us[i]'(by omega))).hi < ((us[i + 1]'h)).hi := by
      intro i h
      have hR := hRfacts i (by omega) (by omega)
      have hO := hOfacts i h (by omega) (by omega)
      obtain ⟨_, _, hlt1⟩ := hR
      have hlt2 := _ll_orun_lo_hi hRT hLn hwf hO
      exact lt_trans hlt1 hlt2
    have h0u : 0 < us.length := by omega
    have hjLu : us.length - 1 < us.length := by omega
    have hRlast := hRfacts (us.length - 1) hjLu hjLu
    obtain ⟨_, _, hltR⟩ := hRlast
    unfold rtBefore at hltR
    have hL := hlast h0u hjLu
    have hF := hfirst h0u
    have hltW := _ll_orun_lo_hi hRT hLn hwf (_ll_orun_concat hLn hL hF)
    have hchain : ((us[0]'h0u)).hi ≤ ((us[us.length - 1]'hjLu)).hi :=
      _ll_chain_le hstep hjLu
    omega

/-- Any nonempty sub-history has a precedence-minimal operation. -/
private theorem _ll_minimal {H : List OpRec} {L : ℕ → List OpRec}
    (hRT : ∀ o, RespectsRT (L o)) (hLn : ∀ o, (L o).Nodup)
    (hwf : WellFormed H)
    {S : List OpRec} (hmem : ∀ x ∈ S, x ∈ H) (hne : S ≠ []) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ _ll_prec H L x m := by
  classical
  have key : ∀ (n : ℕ) (S : List OpRec), S.length ≤ n →
      (∀ x ∈ S, x ∈ H) → S ≠ [] →
      ∃ m ∈ S, ∀ x ∈ S, ¬ _ll_prec H L x m := by
    intro n
    induction n with
    | zero =>
      intro S hlen hmem hne
      have hz : S.length = 0 := by omega
      have hnil : S = [] := List.eq_nil_of_length_eq_zero hz
      subst hnil
      exact absurd rfl hne
    | succ n ih =>
      intro S hlen hmem hne
      obtain ⟨a, haS⟩ : ∃ a, a ∈ S := by
        cases S with
        | nil => exact absurd rfl hne
        | cons b t => exact ⟨b, by simp⟩
      set S' := S.filter (fun x => decide (Relation.TransGen
        (_ll_prec H L) x a)) with hS'def
      by_cases hSe : S' = []
      · refine ⟨a, haS, ?_⟩
        intro x hxS hprec
        have hxS' : x ∈ S' := by
          rw [hS'def, List.mem_filter]
          exact ⟨hxS, decide_eq_true (Relation.TransGen.single hprec)⟩
        rw [hSe] at hxS'
        simp at hxS'
      · have hsub : S'.Sublist S := List.filter_sublist
        have hlen_le : S'.length ≤ S.length := hsub.length_le
        have ha_nmem : a ∉ S' := by
          rw [hS'def, List.mem_filter]
          rintro ⟨_, hdec⟩
          exact _ll_acyclic hRT hLn hwf (of_decide_eq_true hdec)
        have hlen_lt : S'.length < S.length := by
          rcases lt_or_eq_of_le hlen_le with hlt | heq
          · exact hlt
          · have hSeq : S' = S := (List.Sublist.length_eq hsub).mp heq
            exact absurd (hSeq.symm ▸ haS) ha_nmem
        have hmem' : ∀ x ∈ S', x ∈ H := fun x hx => hmem x (hsub.subset hx)
        obtain ⟨m, hmS', hmin'⟩ := ih S' (by omega) hmem' hSe
        have hmS : m ∈ S := hsub.subset hmS'
        refine ⟨m, hmS, ?_⟩
        intro x hxS hprec
        have hxS' : x ∈ S' := by
          rw [hS'def, List.mem_filter]
          refine ⟨hxS, decide_eq_true ?_⟩
          have hxm : Relation.TransGen (_ll_prec H L) x m :=
            Relation.TransGen.single hprec
          have hma : Relation.TransGen (_ll_prec H L) m a := by
            have hmS'' : m ∈ S' := hmS'
            rw [hS'def, List.mem_filter] at hmS''
            exact of_decide_eq_true hmS''.2
          exact Relation.TransGen.trans hxm hma
        exact hmin' x hxS' hprec
  exact key S.length S le_rfl hmem hne

/-- A finite acyclic precedence has a linear extension. -/
private theorem _ll_extend {H : List OpRec} {L : ℕ → List OpRec}
    (hRT : ∀ o, RespectsRT (L o)) (hLn : ∀ o, (L o).Nodup)
    (hwf : WellFormed H)
    {S : List OpRec} (hSn : S.Nodup) (hmem : ∀ x ∈ S, x ∈ H) :
    ∃ lin, lin.Perm S ∧ ∀ a b, a ∈ S → b ∈ S → _ll_prec H L a b →
      _ll_before a b lin := by
  have key : ∀ (n : ℕ) (S : List OpRec), S.length ≤ n → S.Nodup →
      (∀ x ∈ S, x ∈ H) →
      ∃ lin, lin.Perm S ∧ ∀ a b, a ∈ S → b ∈ S → _ll_prec H L a b →
        _ll_before a b lin := by
    intro n
    induction n with
    | zero =>
      intro S hlen hSn hmem
      have hz : S.length = 0 := by omega
      have hnil : S = [] := List.eq_nil_of_length_eq_zero hz
      subst hnil
      refine ⟨[], List.Perm.rfl, ?_⟩
      intro a b ha hb hprec
      simp at ha
    | succ n ih =>
      intro S hlen hSn hmem
      by_cases hSe : S = []
      · subst hSe
        refine ⟨[], List.Perm.rfl, ?_⟩
        intro a b ha hb hprec
        simp at ha
      · obtain ⟨m, hmS, hmin⟩ := _ll_minimal hRT hLn hwf hmem hSe
        set S' := S.filter (fun x => decide (x ≠ m)) with hS'def
        have hsub : S'.Sublist S := List.filter_sublist
        have hmem' : ∀ x ∈ S', x ∈ H := fun x hx => hmem x (hsub.subset hx)
        have hSn' : S'.Nodup := List.Pairwise.filter _ hSn
        have hm_nmem : m ∉ S' := by
          rw [hS'def, List.mem_filter]
          rintro ⟨_, hdec⟩
          exact (of_decide_eq_true hdec) rfl
        have hlen_lt : S'.length < S.length := by
          have hle := hsub.length_le
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · have hSeq : S' = S := (List.Sublist.length_eq hsub).mp heq
            exact absurd (hSeq.symm ▸ hmS) hm_nmem
        obtain ⟨lin', hperm', hbef'⟩ := ih S' (by omega) hSn' hmem'
        obtain ⟨s, t, rfl⟩ := _ll_mem_split hmS
        have hne_s : ∀ x ∈ s, x ≠ m := by
          intro x hxs heq
          subst x
          obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hxs
          have hjLt : j < (s ++ m :: t).length := by
            simp [List.length_append]
            omega
          have hsLt : s.length < (s ++ m :: t).length := by
            simp [List.length_append]
          have e1 : (s ++ m :: t)[j]'hjLt = (s[j]'hj) :=
            _ll_append_left_get hj hjLt
          have e2 : (s ++ m :: t)[s.length]'hsLt = m := by
            rw [List.getElem_append_right (le_refl _)]
            have h0 : s.length - s.length = 0 := by omega
            simp only [h0]
            exact List.getElem_cons_zero m t _
          have hinj := _ll_getElem_inj_of_nodup hSn hjLt hsLt
            (by rw [e1, e2]; exact hjs)
          omega
        have hne_t : ∀ x ∈ t, x ≠ m := by
          intro x hxt heq
          subst x
          obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp hxt
          have hkLt : s.length + 1 + k < (s ++ m :: t).length := by
            simp [List.length_append]
            omega
          have hsLt : s.length < (s ++ m :: t).length := by
            simp [List.length_append]
          have e1 : (s ++ m :: t)[s.length + 1 + k]'hkLt = (t[k]'hk) := by
            rw [List.getElem_append_right
              (show s.length ≤ s.length + 1 + k by omega)]
            have hkEq : s.length + 1 + k - s.length = k + 1 := by omega
            simp only [hkEq]
            exact List.getElem_cons_succ m t k _
          have e2 : (s ++ m :: t)[s.length]'hsLt = m := by
            rw [List.getElem_append_right (le_refl _)]
            have h0 : s.length - s.length = 0 := by omega
            simp only [h0]
            exact List.getElem_cons_zero m t _
          have hinj := _ll_getElem_inj_of_nodup hSn hkLt hsLt
            (by rw [e1, e2]; exact hkt)
          omega
        have hS'eq : S' = s ++ t := by
          have hfs : (s.filter fun x => decide (x ≠ m)) = s :=
            List.filter_eq_self.mpr
              (fun x hxs => decide_eq_true (hne_s x hxs))
          have hft : (t.filter fun x => decide (x ≠ m)) = t :=
            List.filter_eq_self.mpr
              (fun x hxt => decide_eq_true (hne_t x hxt))
          have hmt : ((m :: t).filter fun x => decide (x ≠ m)) = t := by
            rw [List.filter_cons]
            simp only [show decide (m ≠ m) = false by simp]
            simp only [Bool.false_eq_true, ite_false]
            exact hft
          rw [hS'def, List.filter_append, hfs, hmt]
        refine ⟨m :: lin', ?_, ?_⟩
        · have hperm'' : lin'.Perm (s ++ t) := hS'eq ▸ hperm'
          exact (List.Perm.cons m hperm'').trans List.perm_middle.symm
        · intro a b ha hb hprec
          by_cases ham : a = m
          · subst a
            have hbem : b ≠ m := by
              intro hbe
              subst b
              obtain ⟨_, _, hR | hO⟩ := hprec
              · unfold rtBefore at hR
                have hlo := m.lo_lt_hi
                omega
              · exact _ll_before_irrefl (hLn m.obj) hO.2
            have hbS' : b ∈ S' := by
              rw [hS'def, List.mem_filter]
              exact ⟨hb, decide_eq_true hbem⟩
            have hbL : b ∈ lin' := hperm'.mem_iff.mpr hbS'
            obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hbL
            have h0 : 0 < (m :: lin').length := by simp
            have hj1 : j + 1 < (m :: lin').length := by
              simp [List.length_cons]
              omega
            refine ⟨0, j + 1, h0, hj1, Nat.zero_lt_succ j, ?_, ?_⟩
            · exact List.getElem_cons_zero m lin' h0
            · have hcs := List.getElem_cons_succ m lin' j hj1
              rw [hcs]
              exact hjb
          · have hbS' : b ∈ S' := by
              by_cases hbm : b = m
              · subst b
                exact absurd hprec (hmin a ha)
              · rw [hS'def, List.mem_filter]
                exact ⟨hb, decide_eq_true hbm⟩
            have haS' : a ∈ S' := by
              rw [hS'def, List.mem_filter]
              exact ⟨ha, decide_eq_true ham⟩
            obtain ⟨i, j, hi, hj, hlt, hai, haj⟩ := hbef' a b haS' hbS' hprec
            have hi1 : i + 1 < (m :: lin').length := by
              simp [List.length_cons]
              omega
            have hj1 : j + 1 < (m :: lin').length := by
              simp [List.length_cons]
              omega
            refine ⟨i + 1, j + 1, hi1, hj1, by omega, ?_, ?_⟩
            · have hcs := List.getElem_cons_succ m lin' i hi1
              rw [hcs]
              exact hai
            · have hcs := List.getElem_cons_succ m lin' j hj1
              rw [hcs]
              exact haj
  exact key S.length S le_rfl hSn hmem

private theorem _ll_sublist_of_not_mem {x : OpRec} {F D : List OpRec}
    (hsub : F.Sublist (x :: D)) (hxF : x ∉ F) (hxD : x ∉ D) :
    F.Sublist D := by
  have h1 := List.Sublist.filter (fun r => decide (r ≠ x)) hsub
  have hFF : F.filter (fun r => decide (r ≠ x)) = F :=
    List.filter_eq_self.mpr
      (fun r hr => decide_eq_true (fun heq => hxF (heq ▸ hr)))
  have hDD : ((x :: D).filter fun r => decide (r ≠ x)) = D := by
    rw [List.filter_cons]
    simp only [show decide (x ≠ x) = false by simp]
    simp only [Bool.false_eq_true, ite_false]
    exact List.filter_eq_self.mpr
      (fun r hr => decide_eq_true (fun heq => hxD (heq ▸ hr)))
  rw [hFF, hDD] at h1
  exact h1

private theorem _ll_cons_sublist_of_after {c : OpRec} {Lc F : List OpRec}
    (hN : Lc.Nodup) (hsub : F.Sublist Lc) (hcM : c ∈ Lc)
    (hall : ∀ f ∈ F, _ll_before c f Lc) :
    (c :: F).Sublist Lc := by
  induction Lc with
  | nil =>
    simp at hcM
  | cons d D ih =>
    by_cases heq : c = d
    · subst d
      have hDN : D.Nodup := (List.nodup_cons.mp hN).2
      have hcF : c ∉ F := by
        intro hcon
        exact _ll_before_ne hN (hall c hcon) rfl
      have hcD : c ∉ D := (List.nodup_cons.mp hN).1
      have hFD : F.Sublist D := _ll_sublist_of_not_mem hsub hcF hcD
      exact List.cons_sublist_cons.mpr hFD
    · have hDN : D.Nodup := (List.nodup_cons.mp hN).2
      have hcD : c ∈ D := by
        rw [List.mem_cons] at hcM
        rcases hcM with h | h
        · exact absurd h heq
        · exact h
      have hdD : d ∉ D := (List.nodup_cons.mp hN).1
      have hdF : d ∉ F := by
        intro hcon
        have hbef := hall d hcon
        obtain ⟨p, q, hp, hq, hlt, hpc, hqd⟩ := hbef
        have hq0 : q = 0 := _ll_getElem_inj_of_nodup hN hq (by simp)
          (hqd.trans (List.getElem_cons_zero d D _).symm)
        omega
      have hFD : F.Sublist D := _ll_sublist_of_not_mem hsub hdF hdD
      have hallD : ∀ f ∈ F, _ll_before c f D := by
        intro f hf
        have hbef := hall f hf
        obtain ⟨p, q, hp, hq, hlt, hpc, hqd⟩ := hbef
        have hfd : f ≠ d := fun hcon => hdF (hcon ▸ hf)
        cases p with
        | zero =>
          exact absurd (hpc.symm.trans
            (List.getElem_cons_zero d D hp)) heq
        | succ p' =>
          cases q with
          | zero =>
            exact absurd (hqd.symm.trans
              (List.getElem_cons_zero d D hq)) hfd
          | succ q' =>
            have hL : (d :: D).length = D.length + 1 := by simp
            have hp' : p' < D.length := by omega
            have hq' : q' < D.length := by omega
            refine ⟨p', q', hp', hq', by omega, ?_, ?_⟩
            · exact (List.getElem_cons_succ d D p' hp).symm.trans hpc
            · exact (List.getElem_cons_succ d D q' hq).symm.trans hqd
      exact List.Sublist.cons d (ih hDN hFD hcD hallD)

/-- Linearization order agrees with per-object order on shared objects. -/
private theorem _ll_lin_agrees {H : List OpRec} {L : ℕ → List OpRec}
    (_hLn : ∀ o, (L o).Nodup)
    {lin : List OpRec} (hlinN : lin.Nodup)
    (hmemL : ∀ x ∈ lin, x ∈ H)
    (hord : ∀ a b, a ∈ lin → b ∈ lin → _ll_prec H L a b →
      _ll_before a b lin)
    (hLperm : ∀ o, (L o).Perm (proj H o))
    {o : ℕ} {c f : OpRec} (hc : c ∈ lin) (hf : f ∈ lin)
    (hcO : c.obj = o) (hfO : f.obj = o) (hbef : _ll_before c f lin) :
    _ll_before c f (L o) := by
  have hcH := hmemL c hc
  have hfH := hmemL f hf
  have hcP : c ∈ proj H o := by
    unfold proj
    rw [List.mem_filter]
    exact ⟨hcH, by simp [hcO]⟩
  have hfP : f ∈ proj H o := by
    unfold proj
    rw [List.mem_filter]
    exact ⟨hfH, by simp [hfO]⟩
  have hcL : c ∈ L o := (hLperm o).mem_iff.mpr hcP
  have hfL : f ∈ L o := (hLperm o).mem_iff.mpr hfP
  have hne : c ≠ f := _ll_before_ne hlinN hbef
  obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hcL
  obtain ⟨j, hj, hjf⟩ := List.mem_iff_getElem.mp hfL
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact ⟨i, j, hi, hj, hlt, hic, hjf⟩
  · subst j
    exact absurd (hic.symm.trans hjf) hne
  · have hbef2 : _ll_before f c (L o) := ⟨j, i, hj, hi, hgt, hjf, hic⟩
    have hobj : f.obj = c.obj := hfO.trans hcO.symm
    have hbef2' : _ll_before f c (L f.obj) := by
      rw [hfO]
      exact hbef2
    have hprec : _ll_prec H L f c := ⟨hfH, hcH, Or.inr ⟨hobj, hbef2'⟩⟩
    have hbefL := hord f c hf hc hprec
    obtain ⟨p, q, hp, hq, hlt2, hpc, hqf⟩ := hbefL
    obtain ⟨r, s, hr, hs, hlt3, hrc, hsf⟩ := hbef
    have e1 := _ll_getElem_inj_of_nodup hlinN hp hs
      (hpc.trans hsf.symm)
    have e2 := _ll_getElem_inj_of_nodup hlinN hq hr
      (hqf.trans hrc.symm)
    omega

private theorem _ll_filter_sublist {H : List OpRec} {L : ℕ → List OpRec}
    (hLn : ∀ o, (L o).Nodup)
    {lin : List OpRec} (hlinN : lin.Nodup)
    (hmemL : ∀ x ∈ lin, x ∈ H)
    (hord : ∀ a b, a ∈ lin → b ∈ lin → _ll_prec H L a b →
      _ll_before a b lin)
    (hLperm : ∀ o, (L o).Perm (proj H o))
    (o : ℕ) (l : List OpRec) (hsubL : ∀ x ∈ l, x ∈ lin)
    (hrefl : ∀ a b, a ∈ l → b ∈ l → _ll_before a b l →
      _ll_before a b lin) :
    (l.filter fun r => r.obj = o).Sublist (L o) := by
  induction l with
  | nil =>
    show [].Sublist (L o)
    exact List.nil_sublist _
  | cons c rest ih =>
    by_cases hcO : c.obj = o
    · have hFsub : (rest.filter fun r => r.obj = o).Sublist (L o) := by
        apply ih
        · intro x hx
          exact hsubL x (List.mem_cons_of_mem c hx)
        · intro a b ha hb hab
          obtain ⟨i, j, hi, hj, hlt, hai, haj⟩ := hab
          have hL : (c :: rest).length = rest.length + 1 := by simp
          have hi1 : i + 1 < (c :: rest).length := by omega
          have hj1 : j + 1 < (c :: rest).length := by omega
          have habL : _ll_before a b (c :: rest) := by
            refine ⟨i + 1, j + 1, hi1, hj1, by omega, ?_, ?_⟩
            · rw [List.getElem_cons_succ]; exact hai
            · rw [List.getElem_cons_succ]; exact haj
          exact hrefl a b (List.mem_cons_of_mem c ha)
            (List.mem_cons_of_mem c hb) habL
      have hcH : c ∈ H := hmemL c (hsubL c List.mem_cons_self)
      have hcL : c ∈ L o := by
        have hcP : c ∈ proj H o := by
          unfold proj
          rw [List.mem_filter]
          exact ⟨hcH, by simp [hcO]⟩
        exact (hLperm o).mem_iff.mpr hcP
      have hall : ∀ f ∈ rest.filter (fun r => r.obj = o),
          _ll_before c f (L o) := by
        intro f hf
        have hfR : f ∈ rest := List.mem_of_mem_filter hf
        have hfO : f.obj = o :=
          of_decide_eq_true (List.mem_filter.mp hf).2
        have hfLmem : f ∈ lin := hsubL f (List.mem_cons_of_mem c hfR)
        have hcLmem : c ∈ lin := hsubL c List.mem_cons_self
        obtain ⟨j, hj, hjf⟩ := List.mem_iff_getElem.mp hfR
        have hL : (c :: rest).length = rest.length + 1 := by simp
        have hj1 : j + 1 < (c :: rest).length := by omega
        have h0 : 0 < (c :: rest).length := by simp
        have hbefCR : _ll_before c f (c :: rest) := by
          refine ⟨0, j + 1, h0, hj1, Nat.zero_lt_succ j, ?_, ?_⟩
          · exact List.getElem_cons_zero c rest h0
          · rw [List.getElem_cons_succ]; exact hjf
        have hbefL := hrefl c f List.mem_cons_self
          (List.mem_cons_of_mem c hfR) hbefCR
        exact _ll_lin_agrees hLn hlinN hmemL hord hLperm hcLmem hfLmem
          hcO hfO hbefL
      have hFeq : ((c :: rest).filter fun r => r.obj = o) =
          c :: (rest.filter fun r => r.obj = o) := by
        simp [hcO]
      rw [hFeq]
      exact _ll_cons_sublist_of_after (hLn o) hFsub hcL hall
    · have hFeq : ((c :: rest).filter fun r => r.obj = o) =
          (rest.filter fun r => r.obj = o) := by
        simp [hcO]
      rw [hFeq]
      apply ih
      · intro x hx
        exact hsubL x (List.mem_cons_of_mem c hx)
      · intro a b ha hb hab
        obtain ⟨i, j, hi, hj, hlt, hai, haj⟩ := hab
        have hL : (c :: rest).length = rest.length + 1 := by simp
        have hi1 : i + 1 < (c :: rest).length := by omega
        have hj1 : j + 1 < (c :: rest).length := by omega
        have habL : _ll_before a b (c :: rest) := by
          refine ⟨i + 1, j + 1, hi1, hj1, by omega, ?_, ?_⟩
          · rw [List.getElem_cons_succ]; exact hai
          · rw [List.getElem_cons_succ]; exact haj
        exact hrefl a b (List.mem_cons_of_mem c ha)
          (List.mem_cons_of_mem c hb) habL

private theorem _ll_filter_eq {H : List OpRec} {L : ℕ → List OpRec}
    (hLn : ∀ o, (L o).Nodup)
    {lin : List OpRec} (hlinN : lin.Nodup)
    (hperm : lin.Perm H)
    (hord : ∀ a b, a ∈ lin → b ∈ lin → _ll_prec H L a b →
      _ll_before a b lin)
    (hLperm : ∀ o, (L o).Perm (proj H o))
    (o : ℕ) : (lin.filter fun r => r.obj = o) = L o := by
  have hmemL : ∀ x ∈ lin, x ∈ H := fun x hx => hperm.mem_iff.mp hx
  have hBAperm : (lin.filter fun r => r.obj = o).Perm (L o) :=
    (hperm.filter _).trans (hLperm o).symm
  have hsub := _ll_filter_sublist hLn hlinN hmemL hord hLperm o lin
    (fun x hx => hx) (fun a b _ _ hab => hab)
  have hlen := hBAperm.length_eq
  exact (List.Sublist.length_eq hsub).mp hlen

/-- Herlihy-Wing locality, composition direction: a well-formed
history whose projection onto every object is linearizable is
linearizable. -/
theorem linearizable_of_forall_proj (spec : SeqSpec) (H : List OpRec)
    (hwf : WellFormed H) (h : ∀ o, Linearizable spec (proj H o)) :
    Linearizable spec H := by
  have hEx : ∀ o, ∃ lin, lin.Perm (proj H o) ∧ RespectsRT lin ∧
      ∀ o', spec o' ((lin.filter (fun r => r.obj = o')).map
        (fun r => (r.op, r.arg, r.ret))) := by
    intro o
    obtain ⟨hwfP, lin, hperm, hrt, hleg⟩ := h o
    exact ⟨lin, hperm, hrt, hleg⟩
  choose L hLperm hLRT hLleg using hEx
  have hHnodup := _ll_Hnodup hwf
  have hLn : ∀ o, (L o).Nodup := by
    intro o
    have hprojN : (proj H o).Nodup := List.Pairwise.filter _ hHnodup
    exact ((hLperm o).nodup_iff).mpr hprojN
  obtain ⟨lin, hlinPerm, hlinOrd⟩ :=
    _ll_extend hLRT hLn hwf hHnodup (fun x hx => hx)
  have hlinN : lin.Nodup := (hlinPerm.nodup_iff).mpr hHnodup
  refine ⟨hwf, lin, hlinPerm, ?_, ?_⟩
  · rw [RespectsRT, List.pairwise_iff_getElem]
    intro i j hi hj hlt hji
    have hji' : rtBefore (lin[j]'hj) (lin[i]'hi) := hji
    have hmemJ : (lin[j]'hj) ∈ H :=
      hlinPerm.mem_iff.mp (List.getElem_mem hj)
    have hmemI : (lin[i]'hi) ∈ H :=
      hlinPerm.mem_iff.mp (List.getElem_mem hi)
    have hprec : _ll_prec H L (lin[j]'hj) (lin[i]'hi) :=
      ⟨hmemJ, hmemI, Or.inl hji'⟩
    have hbef := hlinOrd _ _ hmemJ hmemI hprec
    obtain ⟨p, q, hp, hq, hlt2, hpc, hqd⟩ := hbef
    have e1 := _ll_getElem_inj_of_nodup hlinN hp hj hpc
    have e2 := _ll_getElem_inj_of_nodup hlinN hq hi hqd
    omega
  · intro o
    have hordL : ∀ a b, a ∈ lin → b ∈ lin → _ll_prec H L a b →
        _ll_before a b lin := fun a b ha hb hprec =>
      hlinOrd a b (hlinPerm.mem_iff.mp ha) (hlinPerm.mem_iff.mp hb) hprec
    have hfilterEq := _ll_filter_eq hLn hlinN hlinPerm hordL hLperm o
    rw [hfilterEq]
    have hLL : ((L o).filter fun r => r.obj = o) = L o := by
      rw [List.filter_eq_self]
      intro x hx
      have hxP : x ∈ proj H o := (hLperm o).mem_iff.mp hx
      unfold proj at hxP
      rw [List.mem_filter] at hxP
      have hxO : x.obj = o := of_decide_eq_true hxP.2
      simp [hxO]
    have hlegO := hLleg o o
    rw [hLL] at hlegO
    exact hlegO

/-- Herlihy-Wing locality, both directions: a well-formed history
is linearizable if and only if its projection onto every object
is linearizable, provided the empty sequence is legal for every
object. -/
theorem linearizable_iff_forall_proj (spec : SeqSpec)
    (hspec : ∀ o, spec o []) (H : List OpRec) (hwf : WellFormed H) :
    Linearizable spec H ↔ ∀ o, Linearizable spec (proj H o) := by
  constructor
  · intro h o
    exact linearizable_project spec hspec H o h
  · intro h
    exact linearizable_of_forall_proj spec H hwf h

end Cslib.Distributed.Linearizability
