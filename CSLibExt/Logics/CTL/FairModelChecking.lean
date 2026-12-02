/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.CTL.ModelChecking
public import Cslib.Foundations.Semantics.LTS.Relation
public import MathlibExt.Logic.Relation.FiniteReachability

/-!
# Fair CTL model checking

An infinite run is fair for a family of state sets when it returns to each set arbitrarily
late. Finite prefixes do not affect fairness. Fair existential next and until reduce to
ordinary existential next and until by requiring a fair continuation from the target.

Reference: J.-P. Katoen,
[*Model Checking*, Lecture 14, “Fairness”](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf),
slides 37, 39–41 and 48, and Baier and Katoen, *Principles of Model Checking*, §6.5.
This module proves the SCC criterion and implements a finite reachability-based checker;
it does not implement the linear-time SCC algorithm or prove a time bound.
-/

@[expose] public section

namespace Cslib.CTL.Fair

variable {State Label Index : Type*} {lts : LTS State Label}

/-- A sequence of states meets each fairness set arbitrarily late: for each index `a` and
bound `n`, some position `j ≥ n` belongs to `accept a`. -/
def VisitsInfinitelyOften (accept : Index → Set State) (ss : ℕ → State) : Prop :=
  ∀ a n, ∃ j ≥ n, ss j ∈ accept a

/-- Removing a finite prefix does not change whether each fairness set is visited infinitely
often. -/
theorem visitsInfinitelyOften_shift {accept : Index → Set State} {ss : ℕ → State} (k : ℕ) :
    VisitsInfinitelyOften accept (Semantics.shiftSeq ss k) ↔ VisitsInfinitelyOften accept ss := by
  constructor
  · intro h a n
    obtain ⟨j, hj, ha⟩ := h a n
    exact ⟨j + k, by omega, ha⟩
  · intro h a n
    obtain ⟨j, hj, ha⟩ := h a (n + k)
    refine ⟨j - k, by omega, ?_⟩
    simpa only [Semantics.shiftSeq, Nat.sub_add_cancel (by omega : k ≤ j)] using ha

/-- Fair existential globally: there is a fair infinite run starting at `s`, and every
position, including the initial one, belongs to `good`. -/
def ExistsGlobally (lts : LTS State Label) (accept : Index → Set State)
    (good : Set State) (s : State) : Prop :=
  ∃ ss : ℕ → State, ss 0 = s ∧ lts.OmegaRun ss ∧
    VisitsInfinitelyOften accept ss ∧ ∀ i, ss i ∈ good

/-- A state is fair when it starts an infinite run that visits every fairness set infinitely
often, without any other condition on the states. -/
def HasFairRun (lts : LTS State Label) (accept : Index → Set State) (s : State) : Prop :=
  ExistsGlobally lts accept Set.univ s

/-- Fair existential next: position one of some fair infinite run starting at `s` lies in
`target`. -/
def ExistsNext (lts : LTS State Label) (accept : Index → Set State)
    (target : Set State) (s : State) : Prop :=
  ∃ ss : ℕ → State, ss 0 = s ∧ lts.OmegaRun ss ∧
    VisitsInfinitelyOften accept ss ∧ ss 1 ∈ target

/-- Fair existential until: some fair infinite run from `s` reaches `target` at position `k`
(possibly zero) and all positions strictly before `k` lie in `side`. -/
def ExistsUntil (lts : LTS State Label) (accept : Index → Set State)
    (side target : Set State) (s : State) : Prop :=
  ∃ (ss : ℕ → State) (k : ℕ), ss 0 = s ∧ lts.OmegaRun ss ∧
    VisitsInfinitelyOften accept ss ∧ ss k ∈ target ∧ ∀ j < k, ss j ∈ side

private def join (pref tail : ℕ → State) (k : ℕ) (i : ℕ) : State :=
  if i < k then pref i else tail (i - k)

private theorem join_eq_prefix {pref tail : ℕ → State} {i k : ℕ}
    (h : tail 0 = pref k) (hi : i ≤ k) : join pref tail k i = pref i := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · simp only [join, ite_eq_left hlt]
  · simpa only [join, lt_irrefl, ite_false, Nat.sub_self] using h

private theorem join_eq_tail {pref tail : ℕ → State} {i k : ℕ} (hi : k ≤ i) :
    join pref tail k i = tail (i - k) := by
  simp only [join, ite_eq_right (not_lt_of_ge hi)]

private theorem join_shift {pref tail : ℕ → State} (k : ℕ) :
    Semantics.shiftSeq (join pref tail k) k = tail := by
  funext i
  rw [Semantics.shiftSeq, join_eq_tail (Nat.le_add_left _ _), Nat.add_sub_cancel]

private theorem omegaRun_join {pref tail : ℕ → State} {k : ℕ}
    (hp : lts.FiniteRun pref k) (ht : lts.OmegaRun tail) (h : tail 0 = pref k) :
    lts.OmegaRun (join pref tail k) := by
  intro i
  by_cases hi : i < k
  · rw [join_eq_prefix h (by omega : i ≤ k), join_eq_prefix h (by omega : i + 1 ≤ k)]
    exact hp i hi
  · rw [join_eq_tail (by omega : k ≤ i), join_eq_tail (by omega : k ≤ i + 1)]
    have eq : i + 1 - k = (i - k) + 1 := by omega
    rw [eq]
    exact ht (i - k)

private theorem fair_join {accept : Index → Set State} {pref tail : ℕ → State} {k : ℕ}
    (ht : VisitsInfinitelyOften accept tail) : VisitsInfinitelyOften accept (join pref tail k) :=
  (visitsInfinitelyOften_shift k).mp (join_shift k ▸ ht)

/-- Fair next is ordinary existential next into the target states that start a fair run. -/
theorem existsNext_iff {accept : Index → Set State} {target : Set State} {s : State} :
    ExistsNext lts accept target s ↔
      PreExists lts (fun t => t ∈ target ∧ HasFairRun lts accept t) s := by
  constructor
  · rintro ⟨ss, h0, hrun, hfair, htar⟩
    obtain ⟨label, he⟩ := hrun 0
    refine ⟨label, ss 1, h0 ▸ he, htar, Semantics.shiftSeq ss 1, rfl,
      Cslib.LTS.omegaRun_shift hrun 1, (visitsInfinitelyOften_shift 1).mpr hfair, ?_⟩
    intro i
    exact Set.mem_univ _
  · rintro ⟨label, t, hstep, htar, tail, h0, hrun, hfair, _⟩
    let pref (i : ℕ) := if i = 0 then s else t
    have hp : lts.FiniteRun pref 1 := by
      intro i hi
      have he : i = 0 := by omega
      subst i
      exact ⟨label, by simpa only [pref, ite_eq_left rfl, Nat.zero_add, Nat.one_ne_zero,
        ite_false] using hstep⟩
    have he : tail 0 = pref 1 := by simpa only [pref, Nat.one_ne_zero, ite_false] using h0
    refine ⟨join pref tail 1, ?_, omegaRun_join hp hrun he, fair_join hfair, ?_⟩
    · rw [join_eq_prefix he (by decide : 0 ≤ 1)]
      rfl
    · rw [join_eq_prefix he (by decide : 1 ≤ 1)]
      exact htar

/-- Fair until reduces to an ordinary finite until prefix. Its endpoint belongs to the
original target and starts a fair run; there is no fairness constraint on the prefix. -/
theorem existsUntil_iff {accept : Index → Set State} {side target : Set State} {s : State} :
    ExistsUntil lts accept side target s ↔
      ∃ (ss : ℕ → State) (k : ℕ), ss 0 = s ∧ lts.FiniteRun ss k ∧
        ss k ∈ target ∧ HasFairRun lts accept (ss k) ∧ ∀ j < k, ss j ∈ side := by
  constructor
  · rintro ⟨ss, k, h0, hrun, hfair, htar, hside⟩
    refine ⟨ss, k, h0, Cslib.LTS.omegaRun_finiteRun hrun, htar, ?_, hside⟩
    exact ⟨Semantics.shiftSeq ss k, by simp only [Semantics.shiftSeq, Nat.zero_add],
      Cslib.LTS.omegaRun_shift hrun k, (visitsInfinitelyOften_shift k).mpr hfair,
      fun _ => Set.mem_univ _⟩
  · rintro ⟨pref, k, h0, hp, htar, ⟨tail, he, ht, hfair, _⟩, hside⟩
    refine ⟨join pref tail k, k, (join_eq_prefix he (Nat.zero_le _)).trans h0,
      omegaRun_join hp ht he, fair_join hfair, ?_, ?_⟩
    · rw [join_eq_prefix he le_rfl]
      exact htar
    · intro j hj
      rw [join_eq_prefix he hj.le]
      exact hside j hj

/-- The subgraph induced by `good`: vertices are the states in `good`, with the original
labelled transitions between them. -/
def induced (lts : LTS State Label) (good : Set State) : LTS good Label :=
  ⟨fun s label t => lts.Tr s.val label t.val⟩

/-- The strongly connected component of `c` consists of the vertices mutually reachable
with it. Reachability includes the path of length zero. -/
def component (lts : LTS State Label) (c : State) : Set State :=
  {q | lts.CanReach c q ∧ lts.CanReach q c}

/-- From `s`, the graph induced by `good` reaches a strongly connected component containing
an edge and a member of each fairness set. An isolated vertex without a loop is not enough. -/
def ReachesAcceptingComponent (lts : LTS State Label) (accept : Index → Set State)
    (good : Set State) (s : State) : Prop :=
  ∃ (hs : s ∈ good) (c : good), (induced lts good).CanReach ⟨s, hs⟩ c ∧
    (∃ (u v : good) (label : Label), u ∈ component (induced lts good) c ∧
      v ∈ component (induced lts good) c ∧ (induced lts good).Tr u label v) ∧
    ∀ a, ∃ v ∈ component (induced lts good) c, v.val ∈ accept a

private theorem reach_of_indices {ss : ℕ → State} (h : lts.OmegaRun ss) {i j : ℕ}
    (hij : i ≤ j) : lts.CanReach (ss i) (ss j) := by
  have hreach := Cslib.LTS.canReach_omegaRun_apply (Cslib.LTS.omegaRun_shift h i) (j - i)
  simpa only [Semantics.shiftSeq, Nat.zero_add, Nat.sub_add_cancel hij] using hreach

private theorem recurrent_state [Finite State] {ss : ℕ → State} {S : Set State}
    (h : ∀ n, ∃ j ≥ n, ss j ∈ S) : ∃ v ∈ S, ∀ n, ∃ j ≥ n, ss j = v := by
  classical
  let _ := Fintype.ofFinite State
  by_contra! hn
  have hbound (v : State) : ∃ n, ∀ j ≥ n, ss j = v → ss j ∉ S := by
    by_cases hv : v ∈ S
    · obtain ⟨n, he⟩ := hn v hv
      exact ⟨n, fun j hj heq => (he j hj heq).elim⟩
    · exact ⟨0, fun _ _ heq => heq.symm ▸ hv⟩
  choose bound hb using hbound
  have hmax (xs : Finset State) : ∃ n, ∀ v ∈ xs, bound v ≤ n := by
    induction xs using Finset.induction_on with
    | empty => exact ⟨0, fun _ hv => (Finset.notMem_empty _ hv).elim⟩
    | @insert a xs ha ih =>
        obtain ⟨n, hn'⟩ := ih
        refine ⟨max (bound a) n, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hmem
        · exact le_max_left _ _
        · exact (hn' v hmem).trans (le_max_right _ _)
  obtain ⟨n, hle⟩ := hmax Finset.univ
  obtain ⟨j, hj, hs⟩ := h n
  exact hb (ss j) j ((hle (ss j) (Finset.mem_univ _)).trans hj) rfl hs

/-- If a fair run from `s` stays in `good` in a finite state space, then `s` reaches a strongly
connected component in the graph induced by `good`. The component has an internal edge and a
member of every fairness set, and the path to it stays in the induced graph. -/
theorem ExistsGlobally.reachesAcceptingComponent [Finite State]
    {accept : Index → Set State} {good : Set State} {s : State}
    (h : ExistsGlobally lts accept good s) : ReachesAcceptingComponent lts accept good s := by
  obtain ⟨ss, h0, hrun, hfair, hgood⟩ := h
  let r (i : ℕ) : good := ⟨ss i, hgood i⟩
  have hr : (induced lts good).OmegaRun r := hrun
  obtain ⟨c, _, hc⟩ := recurrent_state (State := good) (ss := r) (S := Set.univ)
    (fun n => ⟨n, le_rfl, Set.mem_univ _⟩)
  obtain ⟨i, _, hi⟩ := hc 0
  have hs : s ∈ good := h0 ▸ hgood 0
  have hr0 : r 0 = (⟨s, hs⟩ : good) := Subtype.ext h0
  refine ⟨hs, c, ?_, ?_, ?_⟩
  · rw [← hr0, ← hi]
    exact reach_of_indices hr (Nat.zero_le i)
  · obtain ⟨j, hj, hjc⟩ := hc (i + 1)
    obtain ⟨label, he⟩ := hr i
    refine ⟨r i, r (i + 1), label, ?_, ?_, he⟩
    · rw [hi]
      exact ⟨LTS.CanReach.refl _ _, LTS.CanReach.refl _ _⟩
    · refine ⟨?_, ?_⟩
      · rw [← hi]
        exact reach_of_indices hr (Nat.le_succ i)
      · rw [← hjc]
        exact reach_of_indices hr hj
  · intro a
    obtain ⟨q, ha, hq⟩ := recurrent_state (ss := r) (S := {t | t.val ∈ accept a}) (hfair a)
    obtain ⟨j, hj, hjq⟩ := hq i
    obtain ⟨k, hk, hkc⟩ := hc j
    refine ⟨q, ⟨?_, ?_⟩, ha⟩
    · rw [← hi, ← hjq]
      exact reach_of_indices hr hj
    · rw [← hjq, ← hkc]
      exact reach_of_indices hr hk

private theorem finiteRun_join {pref tail : ℕ → State} {k m : ℕ}
    (hp : lts.FiniteRun pref k) (ht : lts.FiniteRun tail m) (h : tail 0 = pref k) :
    lts.FiniteRun (join pref tail k) (k + m) := by
  intro i hi
  by_cases hik : i < k
  · rw [join_eq_prefix h (by omega : i ≤ k), join_eq_prefix h (by omega : i + 1 ≤ k)]
    exact hp i hik
  · rw [join_eq_tail (by omega : k ≤ i), join_eq_tail (by omega : k ≤ i + 1)]
    have he : i + 1 - k = (i - k) + 1 := by omega
    rw [he]
    exact ht (i - k) (by omega)

-- Start with a walk through the internal edge so the tour is nonempty even with no obligations.
private theorem exists_closed_tour [Finite Index] {accept : Index → Set State} {c : State}
    (hedge : ∃ (u v : State) (label : Label), u ∈ component lts c ∧
      v ∈ component lts c ∧ lts.Tr u label v)
    (haccept : ∀ a, ∃ q ∈ component lts c, q ∈ accept a) :
    ∃ (ss : ℕ → State) (k : ℕ), 0 < k ∧ ss 0 = c ∧ ss k = c ∧ lts.FiniteRun ss k ∧
      ∀ a, ∃ i ≤ k, ss i ∈ accept a := by
  classical
  let _ := Fintype.ofFinite Index
  obtain ⟨u, v, label, hu, hv, he⟩ := hedge
  obtain ⟨ls, hls⟩ := hu.1
  obtain ⟨rs, hrs⟩ := hv.2
  have hloop : lts.MTr c (ls ++ label :: rs) c :=
    (LTS.MTr.append_iff (lts := lts)).2 ⟨u, hls, LTS.MTr.stepL he hrs⟩
  have aux (obligations : Finset Index) :
      ∃ (ss : ℕ → State) (k : ℕ), 0 < k ∧ ss 0 = c ∧ ss k = c ∧ lts.FiniteRun ss k ∧
        ∀ a ∈ obligations, ∃ i ≤ k, ss i ∈ accept a := by
    induction obligations using Finset.induction_on with
    | empty =>
        obtain ⟨ss, h0, hk, hr⟩ := LTS.exists_finiteRun_of_mtr hloop
        have hkpos : 0 < (ls ++ label :: rs).length := by
          simp only [List.length_append, List.length_cons]
          omega
        refine ⟨ss, _, hkpos, h0, hk, hr, ?_⟩
        intro a ha
        exact (Finset.notMem_empty a ha).elim
    | @insert a obligations _ ih =>
        obtain ⟨ss, k, hk, h0, hc, hr, hvis⟩ := ih
        obtain ⟨q, hq, ha⟩ := haccept a
        obtain ⟨out, m, hout0, houtq, hout⟩ := LTS.exists_finiteRun_of_canReach hq.1
        obtain ⟨back, n, hbackq, hbackc, hback⟩ := LTS.exists_finiteRun_of_canReach hq.2
        let roundTrip := join out back m
        have hmeet : back 0 = out m := hbackq.trans houtq.symm
        have hround0 : roundTrip 0 = c := (join_eq_prefix hmeet (Nat.zero_le m)).trans hout0
        have hroundEnd : roundTrip (m + n) = c := by
          change join out back m (m + n) = c
          rw [join_eq_tail (Nat.le_add_right m n)]
          have hi : m + n - m = n := by omega
          rw [hi]
          exact hbackc
        have hstart : roundTrip 0 = ss k := hround0.trans hc.symm
        refine ⟨join ss roundTrip k, k + (m + n), by omega,
          (join_eq_prefix hstart (Nat.zero_le k)).trans h0, ?_,
          finiteRun_join hr (finiteRun_join hout hback hmeet) hstart, ?_⟩
        · rw [join_eq_tail (Nat.le_add_right k (m + n))]
          have hi : k + (m + n) - k = m + n := by omega
          rw [hi]
          exact hroundEnd
        · intro a' hmem
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · subst a'
            refine ⟨k + m, by omega, ?_⟩
            rw [join_eq_tail (Nat.le_add_right k m)]
            have hi : k + m - k = m := by omega
            rw [hi]
            change join out back m m ∈ accept a
            rw [join_eq_prefix hmeet le_rfl, houtq]
            exact ha
          · obtain ⟨i, hi, hai⟩ := hvis a' hmem'
            exact ⟨i, by omega, (join_eq_prefix hstart hi).symm ▸ hai⟩
  obtain ⟨ss, k, hk, h0, hc, hr, hv⟩ := aux Finset.univ
  exact ⟨ss, k, hk, h0, hc, hr, fun a => hv a (Finset.mem_univ a)⟩

private theorem repeat_finiteRun {ss : ℕ → State} {k : ℕ} (hk : 0 < k)
    (hclose : ss k = ss 0) (hrun : lts.FiniteRun ss k) :
    lts.OmegaRun (fun i => ss (i % k)) := by
  intro i
  obtain ⟨label, he⟩ := hrun (i % k) (Nat.mod_lt _ hk)
  refine ⟨label, ?_⟩
  change lts.Tr (ss (i % k)) label (ss ((i + 1) % k))
  rw [← Nat.mod_add_mod i k 1]
  by_cases hi : i % k + 1 < k
  · rw [Nat.mod_eq_of_lt hi]
    exact he
  · have hlast : i % k + 1 = k := by have := Nat.mod_lt i hk; omega
    rw [hlast, Nat.mod_self, ← hclose]
    rwa [hlast] at he

private theorem repeat_visits {accept : Index → Set State} {ss : ℕ → State} {k : ℕ}
    (hk : 0 < k) (hclose : ss k = ss 0) (hv : ∀ a, ∃ i ≤ k, ss i ∈ accept a) :
    VisitsInfinitelyOften accept (fun i => ss (i % k)) := by
  intro a n
  obtain ⟨i, hi, hai⟩ := hv a
  have hmod : ss (i % k) ∈ accept a := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · simpa only [Nat.mod_eq_of_lt hlt] using hai
    · simpa only [Nat.mod_self, ← hclose] using hai
  refine ⟨n * k + i, (Nat.le_mul_of_pos_right n hk).trans (Nat.le_add_right _ _), ?_⟩
  simpa only [Nat.mul_add_mod'] using hmod

/-- In a finite state space with finitely many fairness sets, a fair run from `s` staying in
`good` exists exactly when `s` reaches a strongly connected component in the graph induced
by `good` that has an internal edge and a member of every fairness set. The path to the
component stays in the induced graph. For the converse it is followed by repetitions of a
nonempty finite tour within the component. -/
theorem existsGlobally_iff_reachesAcceptingComponent [Finite State] [Finite Index]
    {accept : Index → Set State} {good : Set State} {s : State} :
    ExistsGlobally lts accept good s ↔ ReachesAcceptingComponent lts accept good s := by
  refine ⟨ExistsGlobally.reachesAcceptingComponent, ?_⟩
  rintro ⟨hs, c, reach, hedge, haccept⟩
  let inst : Index → Set good := fun a => {q | q.val ∈ accept a}
  obtain ⟨ss, k, hk, h0, hend, hrun, hv⟩ := exists_closed_tour (accept := inst) hedge haccept
  have hc : ss k = ss 0 := hend.trans h0.symm
  obtain ⟨pref, len, hp0, hpEnd, hp⟩ := LTS.exists_finiteRun_of_canReach reach
  let tail : ℕ → good := fun i => ss (i % k)
  have ht0 : tail 0 = pref len := by
    change ss (0 % k) = pref len
    rw [Nat.zero_mod, h0, hpEnd]
  have hr := omegaRun_join hp (repeat_finiteRun hk hc hrun) ht0
  have hfair := fair_join (pref := pref) (k := len) (repeat_visits hk hc hv)
  refine ⟨fun i => (join pref tail len i).val, ?_, hr, hfair, fun i => (join pref tail len i).2⟩
  exact congrArg Subtype.val ((join_eq_prefix ht0 (Nat.zero_le len)).trans hp0)

section FiniteModelChecking

variable [Fintype State] [Fintype Label] [DecidableEq State]
  [∀ s label t, Decidable (lts.Tr s label t)]

/-- Decide labelled reachability in a finite system using the reflexive-transitive closure
of its unlabelled successor relation. -/
@[instance_reducible] def decidesReach (lts : LTS State Label)
    [∀ s label t, Decidable (lts.Tr s label t)] :
    DecidableRel lts.CanReach := fun s t =>
  let _ : DecidableRel lts.UnlabelledTr := fun u v =>
    inferInstanceAs (Decidable (∃ label, lts.Tr u label v))
  let _ := Relation.decidableReflTransGen lts.UnlabelledTr
  decidable_of_iff _ (lts.reflTransGen_unlabelledTr_iff (s1 := s) (s2 := t))

/-- The induced graph inherits a decision procedure for edges from the original graph. -/
@[instance_reducible] def inducedTrDec (lts : LTS State Label)
    [∀ s label t, Decidable (lts.Tr s label t)] (good : Set State) (x y : good) (label : Label) :
    Decidable ((induced lts good).Tr x label y) :=
  inferInstanceAs (Decidable (lts.Tr x.val label y.val))

/-- Decide whether `s` reaches an accepting strongly connected component of the graph induced
by the finite good-state set, using the finite reachability checker on that graph. -/
@[instance_reducible] def decidesReachesAcceptingComponent [Fintype Index]
    (accept : Index → Finset State) (good : Finset State) (s : State) :
    Decidable (ReachesAcceptingComponent lts (fun a => ↑(accept a)) (↑good) s) :=
  if hs : s ∈ good then by
    let _ : ∀ (x : (↑good : Set State)) label (y : (↑good : Set State)),
        Decidable ((induced lts (↑good : Set State)).Tr x label y) :=
      fun x label y => inducedTrDec lts (↑good) x y label
    let G := induced lts (↑good : Set State)
    let _ : DecidableRel G.CanReach := decidesReach G
    let _ : ∀ (u v : (↑good : Set State)), Decidable (v ∈ component G u) := fun u v =>
      inferInstanceAs (Decidable (G.CanReach u v ∧ G.CanReach v u))
    exact decidable_of_iff
      (∃ c : (↑good : Set State), G.CanReach ⟨s, hs⟩ c ∧
        (∃ (u v : (↑good : Set State)) (label : Label), u ∈ component G c ∧
          v ∈ component G c ∧ G.Tr u label v) ∧
        ∀ a, ∃ v ∈ component G c, v.val ∈ accept a)
      ⟨fun ⟨c, h⟩ => ⟨hs, c, h⟩, fun ⟨_, c, h⟩ => ⟨c, h⟩⟩
  else isFalse fun h => hs h.1

/-- Compute the fair existential-globally set by bounded finite reachability. For each state,
search for a reachable component of the induced graph with an internal edge and a vertex from
each fairness set. This implementation tests reachability by finite fixed points rather than
using a linear-time SCC decomposition. -/
def existsGloballyFin (lts : LTS State Label) [∀ s label t, Decidable (lts.Tr s label t)]
    [Fintype Index] (accept : Index → Finset State) (good : Finset State) : Finset State :=
  haveI := decidesReachesAcceptingComponent (lts := lts) accept good
  Finset.univ.filter (ReachesAcceptingComponent lts (fun a => ↑(accept a)) (↑good))

/-- The finite checker returns exactly the states admitting a fair infinite run in `good`. -/
theorem mem_existsGloballyFin [Fintype Index] {accept : Index → Finset State}
    {good : Finset State} {s : State} :
    s ∈ existsGloballyFin lts accept good ↔
      ExistsGlobally lts (fun a => ↑(accept a)) (↑good) s := by
  rw [existsGloballyFin]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact existsGlobally_iff_reachesAcceptingComponent.symm

/-- Check fair globally with a state condition given by an ordinary CTL formula: first compute
its satisfying set with `Cslib.CTL.sat`, then carry out the fair search inside that set. -/
def satExistsGlobally {Atom : Type*} (lts : LTS State Label)
    [∀ s label t, Decidable (lts.Tr s label t)] (valuation : State → Atom → Prop)
    [∀ s a, Decidable (valuation s a)] [Fintype Index] (accept : Index → Finset State)
    (φ : Formula Atom) : Finset State :=
  existsGloballyFin lts accept (sat lts valuation φ)

/-- Correctness of the fair globally checker when its state condition is a CTL formula. -/
theorem mem_satExistsGlobally {Atom : Type*} {valuation : State → Atom → Prop}
    [∀ s a, Decidable (valuation s a)] [Fintype Index] {accept : Index → Finset State}
    {φ : Formula Atom} {s : State} :
    s ∈ satExistsGlobally lts valuation accept φ ↔
      ExistsGlobally lts (fun a => ↑(accept a)) {t | Satisfies lts valuation t φ} s := by
  rw [satExistsGlobally, mem_existsGloballyFin]
  have heq : (↑(sat lts valuation φ) : Set State) = {t | Satisfies lts valuation t φ} := by
    ext t
    exact mem_sat
  rw [heq]

end FiniteModelChecking

end Cslib.CTL.Fair
