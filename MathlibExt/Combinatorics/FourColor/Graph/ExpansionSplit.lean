/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Expansion

/-!
# Expanding a contracted edge at a split

Let `R'` be a planar rotation system of `G / xy` and `t₀, t₁, …, t_{D-1}` the darts leaving the
merged vertex in rotation order, with heads `w₀, …, w_{D-1}`. Suppose that the heads adjacent to
`x` are exactly `w₀, …, w_{L-1}`, that among these only `w₀` and `w_{L-1}` may also be adjacent to
`y`, and that `y` has a neighbour besides `x`. Then `G` has a planar rotation system
(`exists_planar_of_split`): insert the edges `y w_{L-1}` and `y w₀` where needed and expand the
merged vertex into the edge `x y`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm Function Expansion

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} (hxy : G.Adj x y) [DecidableRel (contractEdge G x y).Adj]

/-- **Expanding a contracted edge.** Let $G$ be connected without isolated vertices, let $xy$ be
an edge such that $G / xy$ has no isolated vertices, let $R'$ be a planar rotation system of
$G / xy$, let $t_0$ be a dart leaving the merged vertex, and let $t_r = \rho'^r(t_0)$, $r < D$
(the period of $t_0$), be the darts leaving the merged vertex, with heads $w_r$. If $x$ is
adjacent to $w_r$ exactly for $r < L$, where $1 \le L \le D$, and $y$ is adjacent to no $w_r$
with $0 < r < L - 1$ but to some $w_r$, then $G$ has a planar rotation system. -/
theorem exists_planar_of_split (R' : RotationSystem (contractEdge G x y))
    (hp : R'.toHypermap.Planar) (t₀ : (contractEdge G x y).Dart)
    (ht₀ : t₀.fst = ⟨x, G.ne_of_adj hxy⟩) (L : ℕ) (hL : 1 ≤ L)
    (hLD : L ≤ minimalPeriod R'.rot t₀)
    (hA : ∀ r < L, G.Adj x ((R'.rot^[r] t₀).snd : V))
    (hAc : ∀ r, L ≤ r → r < minimalPeriod R'.rot t₀ → ¬ G.Adj x ((R'.rot^[r] t₀).snd : V))
    (hBint : ∀ r, 0 < r → r + 1 < L → ¬ G.Adj y ((R'.rot^[r] t₀).snd : V))
    (hyB : ∃ r < minimalPeriod R'.rot t₀, G.Adj y ((R'.rot^[r] t₀).snd : V))
    (hiso' : ∀ v, ∃ u, (contractEdge G x y).Adj v u)
    (hiso : ∀ v, ∃ w, G.Adj v w) (hconn : G.Connected) :
    ∃ R : RotationSystem G, R.toHypermap.Planar := by
  classical
  have hne := G.ne_of_adj hxy
  set D := minimalPeriod R'.rot t₀ with hD
  set z : {v // v ≠ y} := ⟨x, hne⟩ with hz
  set t : ℕ → (contractEdge G x y).Dart := fun r => R'.rot^[r] t₀ with ht
  set P := posDart hxy R' t₀ with hP
  set w : ℕ → V := fun r => ((t r).snd : V) with hw
  -- positions around the merged vertex
  have hDpos : 0 < D :=
    minimalPeriod_pos_of_mem_periodicPts (R'.rot.injective.mem_periodicPts t₀)
  have htfst : ∀ r, (t r).fst = z := fun r => (R'.fst_rot_iterate t₀ r).trans ht₀
  have htinj : ∀ r < D, ∀ r' < D, t r = t r' → r = r' := fun r hr r' hr' h =>
    (iterate_eq_iterate_iff_of_lt_minimalPeriod hr hr').mp h
  have hPinj : ∀ r < D, ∀ r' < D, P r = P r' → r = r' := fun r hr r' hr' h =>
    htinj r hr r' hr' (liftDart_injective hxy h)
  have htall : ∀ s : (contractEdge G x y).Dart, s.fst = z → ∃ r < D, t r = s := by
    intro s hs
    obtain ⟨k, hk⟩ := (R'.sameCycle t₀ s (ht₀.trans hs.symm)).exists_nat_pow_eq
    refine ⟨k % D, Nat.mod_lt _ hDpos, ?_⟩
    simp only [ht]
    rw [iterate_mod_minimalPeriod_eq, ← coe_pow, hk]
  have hwx : ∀ r, w r ≠ x := by
    intro r h
    have h1 : (t r).snd = z := Subtype.ext h
    exact (t r).fst_ne_snd ((htfst r).trans h1.symm)
  have hwy : ∀ r, w r ≠ y := fun r => (t r).snd.2
  have hPfst : ∀ r, G.Adj x (w r) → (P r).fst = x := fun r h =>
    liftVertex_of_eq_of_adj (by rw [htfst]) h
  have hPfst' : ∀ r, ¬ G.Adj x (w r) → (P r).fst = y := fun r h =>
    liftVertex_of_eq_of_not_adj (by rw [htfst]) h
  have hPsnd : ∀ r, (P r).snd = w r := fun r => liftVertex_of_ne (hwx r)
  have hPr : ∀ r, P r ∈ Set.range (liftDart hxy) := fun r => ⟨_, rfl⟩
  have hlamP : ∀ r, lam hxy (P r) = z := fun r => (lam_liftDart hxy _).trans (htfst r)
  have hlamw : ∀ r, contractMap hne (w r) = ⟨w r, hwy r⟩ := fun r => contractMap_of_ne hne _
  have hlamPs : ∀ r, lam hxy (P r).symm = ⟨w r, hwy r⟩ := fun r => by
    change contractMap hne (P r).snd = _
    rw [hPsnd]
    exact hlamw r
  have hz_ne : ∀ r, (⟨w r, hwy r⟩ : {v // v ≠ y}) ≠ z := fun r h =>
    hwx r (congrArg Subtype.val h)
  -- the initial state
  set S₀ := ExpState.init hxy R' t₀ L with hS₀
  have hS₀n : S₀.n = liftPerm hxy R'.rot := rfl
  have hS₀ins : S₀.ins = ∅ := rfl
  -- the edge `y w_{L-1}`
  obtain ⟨S₁, hS₁ins, hS₁yes, hS₁no⟩ : ∃ S₁ : ExpState hxy R' t₀ L,
      (∀ δ ∈ S₁.ins, (δ.fst = y ∧ δ.snd = w (L - 1)) ∨ (δ.fst = w (L - 1) ∧ δ.snd = y)) ∧
      (∀ h1 : G.Adj y (w (L - 1)), (⟨(y, w (L - 1)), h1⟩ : G.Dart) ∈ S₁.ins ∧
        (⟨(w (L - 1), y), h1.symm⟩ : G.Dart) ∈ S₁.ins ∧
        S₁.n (P (L - 1)) = ⟨(y, w (L - 1)), h1⟩) ∧
      (¬ G.Adj y (w (L - 1)) → S₁ = S₀) := by
    by_cases h1 : G.Adj y (w (L - 1))
    · set p : G.Dart := ⟨(y, w (L - 1)), h1⟩ with hpdef
      set a := P (L - 1) with ha
      set b := S₀.n.symm a.symm with hb
      have hAL : G.Adj x (w (L - 1)) := hA (L - 1) (by omega)
      have hpnr : p ∉ Set.range (liftDart hxy) := notMem_range_of_fst_eq_y hxy rfl hAL
      have hqnr : p.symm ∉ Set.range (liftDart hxy) :=
        notMem_range_of_snd_eq_y hxy rfl hAL.symm
      have hbr : b ∈ Set.range (liftDart hxy) := by
        rw [hb, hS₀n, ha, hP, posDart, ← liftDart_symm, liftPerm_symm_liftDart]
        exact ⟨_, rfl⟩
      have hnb : S₀.n b = a.symm := S₀.n.apply_symm_apply _
      have hlamb : lam hxy b = ⟨w (L - 1), hwy _⟩ := by
        have := S₀.lam_n b
        rw [hnb] at this
        rw [← this, ha]
        exact hlamPs (L - 1)
      have hab : (S₀.e * S₀.n).SameCycle a b := by
        refine SameCycle.symm ⟨1, ?_⟩
        rw [zpow_one, Perm.mul_apply, hnb, S₀.e_symm _ (Or.inl ?_), Dart.symm_symm]
        rw [ha, hP, posDart, ← liftDart_symm]
        exact ⟨_, rfl⟩
      have habne : a ≠ b := fun h => hz_ne (L - 1) (by rw [← hlamb, ← h, ha, hlamP])
      refine ⟨S₀.insert (p := p) (q := p.symm) (a := a) (b := b) hpnr
        (fun h => hne (congrArg (fun δ : G.Dart => δ.fst) h).symm)
        (fun h => hwx (L - 1) (congrArg (fun δ : G.Dart => δ.snd) h))
        (by rw [hS₀ins]; exact Finset.notMem_empty _) rfl hqnr
        (fun h => hwx (L - 1) (congrArg (fun δ : G.Dart => δ.fst) h))
        (fun h => hwy (L - 1) (congrArg (fun δ : G.Dart => δ.fst) h))
        (by rw [hS₀ins]; exact Finset.notMem_empty _) (Or.inl (hPr _)) (Or.inl hbr) hab
        (by rw [ha, hlamP]; exact (contractMap_y hne).symm)
        (by rw [hlamb]; exact (hlamw (L - 1)).symm)
        (fun r hr => ⟨fun h => absurd (hPinj r (by omega) (L - 1) (by omega) h) (by omega),
          fun h => hz_ne (L - 1) (by rw [← hlamb, ← h, hlamP])⟩), ?_, ?_, ?_⟩
      · intro δ hδ
        change δ ∈ Insert.insert p (Insert.insert p.symm S₀.ins) at hδ
        rw [hS₀ins] at hδ
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hδ
        rcases hδ with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · intro h1'
        refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          ?_⟩
        change (S₀.n * swap a p * swap b p.symm) a = p
        have hap' : a ≠ p.symm := fun h => hqnr (h ▸ hPr _)
        rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne habne hap', swap_apply_left]
        exact (S₀.fixed p hpnr (by rw [hS₀ins]; exact Finset.notMem_empty _)).2
      · intro h; exact absurd h1 h
    · exact ⟨S₀, by rw [hS₀ins]; simp, fun h => absurd h h1, fun _ => rfl⟩
  -- the edge `y w₀`
  have hw0L : 2 ≤ L → w 0 ≠ w (L - 1) := by
    intro hL2 h
    have h' : t 0 = t (L - 1) := Dart.ext _ _ (Prod.ext ((htfst 0).trans (htfst _).symm)
      (Subtype.ext h))
    exact absurd (htinj 0 hDpos (L - 1) (by omega) h') (by omega)
  obtain ⟨S₂, hS₂ins, hS₂sub, hS₂yes, hS₂no⟩ : ∃ S₂ : ExpState hxy R' t₀ L,
      (∀ δ ∈ S₂.ins, δ ∈ S₁.ins ∨ (δ.fst = y ∧ δ.snd = w 0) ∨ (δ.fst = w 0 ∧ δ.snd = y)) ∧
      S₁.ins ⊆ S₂.ins ∧
      (∀ h0 : 2 ≤ L ∧ G.Adj y (w 0), (⟨(y, w 0), h0.2⟩ : G.Dart) ∈ S₂.ins ∧
        (⟨(w 0, y), h0.2.symm⟩ : G.Dart) ∈ S₂.ins ∧
        S₂.n (S₁.n.symm (P 0)) = ⟨(y, w 0), h0.2⟩ ∧
        ∀ δ, lam hxy δ = z → δ ∈ Set.range (liftDart hxy) → δ ≠ S₁.n.symm (P 0) →
          S₂.n δ = S₁.n δ) ∧
      (¬ (2 ≤ L ∧ G.Adj y (w 0)) → S₂ = S₁) := by
    by_cases h0 : 2 ≤ L ∧ G.Adj y (w 0)
    · set p : G.Dart := ⟨(y, w 0), h0.2⟩ with hpdef
      set a := S₁.n.symm (P 0) with ha
      set b := (P 0).symm with hb
      have hA0 : G.Adj x (w 0) := hA 0 (by omega)
      have hpnr : p ∉ Set.range (liftDart hxy) := notMem_range_of_fst_eq_y hxy rfl hA0
      have hqnr : p.symm ∉ Set.range (liftDart hxy) :=
        notMem_range_of_snd_eq_y hxy rfl hA0.symm
      have hpS : p ∉ S₁.ins := fun h => by
        rcases hS₁ins p h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hw0L h0.1 h'
        · exact hwy (L - 1) h'.symm
      have hqS : p.symm ∉ S₁.ins := fun h => by
        rcases hS₁ins p.symm h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hwy 0 h'
        · exact hw0L h0.1 h'
      have hna : S₁.n a = P 0 := S₁.n.apply_symm_apply _
      have har : a ∈ Set.range (liftDart hxy) ∨ a ∈ S₁.ins := by
        by_contra hno
        push Not at hno
        have hfix := (S₁.fixed a hno.1 hno.2).2
        rw [hna] at hfix
        exact hno.1 (hfix ▸ hPr 0)
      have hbr : b ∈ Set.range (liftDart hxy) := by
        rw [hb, hP, posDart, ← liftDart_symm]
        exact ⟨_, rfl⟩
      have hlama : lam hxy a = z := by
        have := S₁.lam_n a
        rw [hna, hlamP] at this
        exact this.symm
      have hab : (S₁.e * S₁.n).SameCycle a b :=
        ⟨1, by rw [zpow_one, Perm.mul_apply, hna, S₁.e_symm _ (Or.inl (hPr 0))]⟩
      have habne : a ≠ b := fun h => hz_ne 0 (by rw [← hlamPs 0, ← hb, ← h, hlama])
      refine ⟨S₁.insert (p := p) (q := p.symm) (a := a) (b := b) hpnr
        (fun h => hne (congrArg (fun δ : G.Dart => δ.fst) h).symm)
        (fun h => hwx 0 (congrArg (fun δ : G.Dart => δ.snd) h))
        hpS rfl hqnr
        (fun h => hwx 0 (congrArg (fun δ : G.Dart => δ.fst) h))
        (fun h => hwy 0 (congrArg (fun δ : G.Dart => δ.fst) h))
        hqS har (Or.inl hbr) hab
        (by rw [hlama]; exact (contractMap_y hne).symm)
        (by rw [hb, hlamPs 0]; exact (hlamw 0).symm)
        (fun r hr => ⟨fun h => by
          have h1 : S₁.n (P r) = P (r + 1) := S₁.succ r hr
          rw [show P r = a from h, hna] at h1
          exact absurd (hPinj (r + 1) (by omega) 0 hDpos h1.symm) (by omega),
          fun h => hz_ne 0 (by rw [← hlamPs 0, ← hb, ← h, hlamP])⟩), ?_, ?_, ?_, ?_⟩
      · intro δ hδ
        change δ ∈ Insert.insert p (Insert.insert p.symm S₁.ins) at hδ
        simp only [Finset.mem_insert] at hδ
        rcases hδ with rfl | rfl | hδ
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl hδ
      · intro δ hδ
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hδ)
      · intro h0'
        have hap' : a ≠ p.symm := fun h => by
          rcases har with har | har
          · exact hqnr (h ▸ har)
          · exact hqS (h ▸ har)
        refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          ?_, ?_⟩
        · change (S₁.n * swap a p * swap b p.symm) a = p
          rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne habne hap',
            swap_apply_left]
          exact (S₁.fixed p hpnr hpS).2
        · intro δ hδz hδr hδa
          change (S₁.n * swap a p * swap b p.symm) δ = S₁.n δ
          have hδb : δ ≠ b := fun h => hz_ne 0 (by rw [← hlamPs 0, ← hb, ← h, hδz])
          have hδp : δ ≠ p := fun h => hpnr (h ▸ hδr)
          have hδq : δ ≠ p.symm := fun h => hqnr (h ▸ hδr)
          rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hδb hδq,
            swap_apply_of_ne_of_ne hδa hδp]
      · intro h; exact absurd h0 h
    · exact ⟨S₁, fun δ hδ => Or.inl hδ, subset_rfl, fun h => absurd h h0, fun _ => rfl⟩
  -- common neighbours of `x` and `y` sit at the ends of the interval
  have hpos : ∀ v, v ≠ y → G.Adj x v → ∃ r < D, w r = v := by
    intro v hvy hxv
    have hvx : v ≠ x := (G.ne_of_adj hxv).symm
    have hadj : (contractEdge G x y).Adj z ⟨v, hvy⟩ :=
      (contractEdge_adj_merged hne).mpr ⟨hvx, Or.inl hxv⟩
    obtain ⟨r, hr, htr⟩ := htall ⟨(z, ⟨v, hvy⟩), hadj⟩ rfl
    exact ⟨r, hr, by rw [hw]; simp only [htr]⟩
  have hltL : ∀ r < D, G.Adj x (w r) → r < L := fun r hr h => by
    by_contra hlt
    exact hAc r (by omega) hr h
  have hcommon : ∀ v, v ≠ y → G.Adj x v → G.Adj y v →
      (v = w (L - 1) ∧ G.Adj y (w (L - 1))) ∨ (v = w 0 ∧ 2 ≤ L ∧ G.Adj y (w 0)) := by
    intro v hvy hxv hyv
    obtain ⟨r, hr, rfl⟩ := hpos v hvy hxv
    have hrL := hltL r hr hxv
    by_cases hr1 : r = L - 1
    · subst hr1
      exact Or.inl ⟨rfl, hyv⟩
    · have hr0 : r = 0 := by
        by_contra hr0
        exact hBint r (by omega) (by omega) hyv
      subst hr0
      exact Or.inr ⟨rfl, by omega, hyv⟩
  have hS₀val : S₀.n (P (L - 1)) = P L := by
    rw [hS₀n, hP, posDart, liftPerm_liftDart, ← iterate_succ_apply' (f := R'.rot),
      Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
    rfl
  have hPD : P D = P 0 := by
    rw [hP, posDart, posDart, hD, iterate_minimalPeriod]
    rfl
  -- finishing
  refine S₂.finish hp ht₀ hL ?_ ?_ ?_ ?_ ?_ ?_ hiso hconn
  · -- every dart that is not a lift is `x → y`, `y → x` or inserted
    intro δ hδ
    rcases mem_range_liftDart_or hxy δ with h | h | h | ⟨hfy, hadj⟩ | ⟨hsy, hadj⟩
    · exact absurd h hδ
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      have hvy : δ.snd ≠ y := fun h => δ.fst_ne_snd (hfy.trans h.symm)
      have hyv : G.Adj y δ.snd := hfy ▸ δ.adj
      rcases hcommon δ.snd hvy hadj hyv with ⟨hv, h1⟩ | ⟨hv, h0⟩
      · have h := hS₂sub (hS₁yes h1).1
        convert h using 1
        exact Dart.ext _ _ (Prod.ext hfy hv)
      · have h := (hS₂yes h0).1
        convert h using 1
        exact Dart.ext _ _ (Prod.ext hfy hv)
    · right; right
      have hvy : δ.fst ≠ y := fun h => δ.fst_ne_snd (h.trans hsy.symm)
      have hyv : G.Adj y δ.fst := (hsy ▸ δ.adj).symm
      rcases hcommon δ.fst hvy hadj.symm hyv with ⟨hv, h1⟩ | ⟨hv, h0⟩
      · have h := hS₂sub (hS₁yes h1).2.1
        convert h using 1
        exact Dart.ext _ _ (Prod.ext hv hsy)
      · have h := (hS₂yes h0).2.1
        convert h using 1
        exact Dart.ext _ _ (Prod.ext hv hsy)
  · -- the dart after the lift of `t_{L-1}` is not the lift of `t₀`
    have hnr : ∀ δ : G.Dart, δ ∉ Set.range (liftDart hxy) → δ ≠ P 0 := fun δ hδ h =>
      hδ (h ▸ hPr 0)
    by_cases h0 : 2 ≤ L ∧ G.Adj y (w 0)
    · obtain ⟨_, _, hval, hrest⟩ := hS₂yes h0
      by_cases ha2 : P (L - 1) = S₁.n.symm (P 0)
      · change S₂.n (P (L - 1)) ≠ P 0
        rw [ha2, hval]
        exact hnr _ (notMem_range_of_fst_eq_y hxy rfl (hA 0 (by omega)))
      · change S₂.n (P (L - 1)) ≠ P 0
        rw [hrest _ (hlamP _) (hPr _) ha2]
        by_cases h1 : G.Adj y (w (L - 1))
        · rw [(hS₁yes h1).2.2]
          exact hnr _ (notMem_range_of_fst_eq_y hxy rfl (hA (L - 1) (by omega)))
        · rw [hS₁no h1]
          intro h
          exact ha2 (by rw [hS₁no h1, ← h]; exact (S₀.n.symm_apply_apply _).symm)
    · change S₂.n (P (L - 1)) ≠ P 0
      rw [hS₂no h0]
      by_cases h1 : G.Adj y (w (L - 1))
      · rw [(hS₁yes h1).2.2]
        exact hnr _ (notMem_range_of_fst_eq_y hxy rfl (hA (L - 1) (by omega)))
      · rw [hS₁no h1, hS₀val]
        rcases Nat.lt_or_ge L D with hlt | hge
        · intro h
          exact absurd (hPinj L hlt 0 hDpos h) (by omega)
        · exfalso
          obtain ⟨r, hr, hyr⟩ := hyB
          by_cases hr1 : r = L - 1
          · exact h1 (hr1 ▸ hyr)
          by_cases hr0 : r = 0
          · subst hr0
            exact h0 ⟨by omega, hyr⟩
          · exact hBint r (by omega) (by omega) hyr
  · intro r hr
    exact hPfst r (hA r hr)
  · -- the darts at `x`
    intro δ hδ
    by_cases hsy : δ.snd = y
    · exact Or.inl (Dart.ext _ _ (Prod.ext hδ hsy))
    right
    have hδr : δ ∈ Set.range (liftDart hxy) := by
      rcases mem_range_liftDart_or hxy δ with h | h | h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (by rw [h]; rfl : δ.snd = y) hsy
      · exact absurd (hδ.symm.trans (by rw [h]; rfl : δ.fst = y)) hne
      · exact absurd (hδ.symm.trans h) hne
      · exact absurd h hsy
    obtain ⟨s, rfl⟩ := hδr
    have hs : s.fst = z := by
      rw [← lam_liftDart hxy s]
      change contractMap hne (liftDart hxy s).fst = z
      rw [hδ]
      exact contractMap_of_ne hne hne
    obtain ⟨r, hr, htr⟩ := htall s hs
    have hPr' : P r = liftDart hxy s := by rw [hP, posDart]; exact congrArg _ htr
    refine ⟨r, hltL r hr ?_, hPr'.symm⟩
    by_contra hxw
    have := hPfst' r hxw
    rw [hPr', hδ] at this
    exact hne this
  · intro r hr r' hr' h
    exact hPinj r (by omega) r' (by omega) h
  · exact R'.numOrbits_rot hiso'

end MetaMathlibExt.FourColor
