/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencyChase
public import Mathlib.Data.Set.Card

/-!
# The chase for inclusion dependencies has a unique result

Call a set of atoms closed when it contains `new(σ, ū)` whenever it contains `R(ū)`, for
`σ = R[α] ⊆ P[β]` in `Σ`. The least closed set containing the atoms of `I` is the union of the
layers `L₀ = I`, `Lₖ₊₁ = Lₖ ∪ {new(σ, ū) : σ ∈ Σ, R(ū) ∈ Lₖ}`. Every chase sequence stays inside
it, and its result is closed (a finite one is saturated, an infinite one is fair), so every result
is this least closed set. A finite result is finite, while the sets of an infinite sequence grow
strictly, so the two kinds of sequences cannot both exist. Conversely, the sequence that always
adds a candidate atom of least layer either gets stuck, giving a finite chase sequence, or runs
forever; then it is fair, since the candidates of bounded layer are finitely many.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 11.6 and the preceding discussion (pp. 80–81).
-/

@[expose] public section

namespace Cslib.Databases.INDChase

variable {S : RelationalSchema} {C V : Type*}

/-- A set of atoms is closed under a set of inclusion dependencies when it contains `new(σ, ū)`
whenever it contains `R(ū)`, for every dependency `σ` of the set with left-hand relation `R`. -/
def IsClosed (deps : Set (IND S)) (X : Set (Atom S (Term S C V))) : Prop :=
  ∀ σ ∈ deps, ∀ ū, ⟨σ.source, ū⟩ ∈ X → newAtom σ ū ∈ X

/-- The atoms added by one round: `new(σ, ū)` for `σ` in `deps` and `R(ū)` in `X`. -/
private def round (deps : Set (IND S)) (X : Set (Atom S (Term S C V))) :
    Set (Atom S (Term S C V)) :=
  {B | ∃ σ ∈ deps, ∃ ū, ⟨σ.source, ū⟩ ∈ X ∧ B = newAtom σ ū}

/-- The layers of the closure. -/
private def layer (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    ℕ → Set (Atom S (Term S C V))
  | 0 => atomsOf I
  | k + 1 => layer deps I k ∪ round deps (layer deps I k)

private theorem layer_mono (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    Monotone (layer deps I) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

private theorem round_finite {deps : Set (IND S)} (hdeps : deps.Finite)
    {X : Set (Atom S (Term S C V))} (hX : X.Finite) : (round deps X).Finite := by
  refine (hdeps.biUnion fun σ _ => ((hX.preimage
    (f := fun ū : S.Attr σ.source → Term S C V => (⟨σ.source, ū⟩ : Atom S (Term S C V)))
    (fun _ _ _ _ h => sigma_mk_injective h)).image (newAtom σ))).subset ?_
  rintro B ⟨σ, hσ, ū, hū, rfl⟩
  exact Set.mem_biUnion hσ ⟨ū, hū, rfl⟩

private theorem atomsOf_finite (I : FDChase.AtomSet S C V) : (atomsOf I).Finite := by
  refine (Set.finite_iUnion fun R => (I.property R).image
    (fun t => (⟨R, Term.input ∘ t⟩ : Atom S (Term S C V)))).subset ?_
  rintro ⟨R, u⟩ ⟨t, ht, he⟩
  exact Set.mem_iUnion.mpr ⟨R, t, ht, by simp only at he; rw [he]⟩

private theorem layer_finite {deps : Set (IND S)} (hdeps : deps.Finite)
    (I : FDChase.AtomSet S C V) : ∀ k, (layer deps I k).Finite
  | 0 => atomsOf_finite I
  | k + 1 => (layer_finite hdeps I k).union (round_finite hdeps (layer_finite hdeps I k))

/-- The closure: the union of the layers. -/
private def closure (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    Set (Atom S (Term S C V)) :=
  ⋃ k, layer deps I k

private theorem closure_isClosed (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    IsClosed deps (closure deps I) := by
  intro σ hσ ū hū
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hū
  exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr ⟨σ, hσ, ū, hk, rfl⟩⟩

private theorem closure_subset {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {X : Set (Atom S (Term S C V))} (hI : atomsOf I ⊆ X) (hX : IsClosed deps X) :
    closure deps I ⊆ X := by
  have : ∀ k, layer deps I k ⊆ X := by
    intro k
    induction k with
    | zero => exact hI
    | succ k ih =>
      rintro B (hB | ⟨σ, hσ, ū, hū, rfl⟩)
      · exact ih hB
      · exact hX σ hσ ū (ih hū)
  exact Set.iUnion_subset this

/-- Every set of a chase sequence lies in the closure. -/
private theorem sets_subset_closure {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {sets : ℕ → Set (Atom S (Term S C V))} (h0 : sets 0 = atomsOf I) {n : ℕ}
    (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) :
    ∀ i ≤ n, sets i ⊆ closure deps I := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact fun B hB => Set.mem_iUnion.mpr ⟨0, hB⟩
  | succ i ih =>
    intro hi
    obtain ⟨σ, hσ, ū, ⟨hmem, -⟩, he⟩ := hstep i hi
    rw [he]
    exact Set.insert_subset (closure_isClosed deps I σ hσ ū (ih (Nat.le_of_succ_le hi) hmem))
      (ih (Nat.le_of_succ_le hi))

private theorem sets_zero_subset {deps : Set (IND S)} {sets : ℕ → Set (Atom S (Term S C V))}
    {n : ℕ} (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) :
    ∀ i ≤ n, sets 0 ⊆ sets i := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    exact (ih (Nat.le_of_succ_le hi)).trans (hstep i hi).subset

private theorem FiniteChaseSequence.result_eq_closure {deps : Set (IND S)}
    {I : FDChase.AtomSet S C V} (s : FiniteChaseSequence deps I) :
    s.result = closure deps I := by
  refine Set.Subset.antisymm (sets_subset_closure s.sets_zero s.step s.length le_rfl)
    (closure_subset ?_ fun σ hσ ū hū => s.terminal σ hσ ū hū)
  rw [← s.sets_zero]
  exact sets_zero_subset s.step s.length le_rfl

private theorem InfiniteChaseSequence.result_eq_closure {deps : Set (IND S)}
    {I : FDChase.AtomSet S C V} (s : InfiniteChaseSequence deps I) :
    s.result = closure deps I := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i =>
    sets_subset_closure s.sets_zero (n := i) (fun j _ => s.step j) i le_rfl) (closure_subset ?_ ?_)
  · rw [← s.sets_zero]
    exact Set.subset_iUnion s.sets 0
  · intro σ hσ ū hū
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hū
    obtain ⟨j, -, hj⟩ := s.fair i σ hσ ū hi
    exact Set.mem_iUnion.mpr ⟨j, hj⟩

private theorem mem_closure_of_mem_layer {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {B : Atom S (Term S C V)} {k : ℕ} (h : B ∈ layer deps I k) : B ∈ closure deps I :=
  Set.mem_iUnion.mpr ⟨k, h⟩

private theorem atomsOf_subset_closure (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    atomsOf I ⊆ closure deps I := fun _ hB => mem_closure_of_mem_layer (k := 0) hB

/-! ### The least-layer chase -/

/-- The candidate atoms at `X`: `new(σ, ū)` for the applicable pairs `(σ, ū)`. -/
private def cands (deps : Set (IND S)) (X : Set (Atom S (Term S C V))) :
    Set (Atom S (Term S C V)) :=
  {B | ∃ σ ∈ deps, ∃ ū, Applicable X σ ū ∧ B = newAtom σ ū}

open Classical in
/-- The layer of an atom of the closure (zero outside it). -/
private noncomputable def rank (deps : Set (IND S)) (I : FDChase.AtomSet S C V)
    (B : Atom S (Term S C V)) : ℕ :=
  if h : ∃ k, B ∈ layer deps I k then Nat.find h else 0

private theorem mem_layer_rank {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {B : Atom S (Term S C V)} (h : B ∈ closure deps I) : B ∈ layer deps I (rank deps I B) := by
  classical
  have h' : ∃ k, B ∈ layer deps I k := Set.mem_iUnion.mp h
  simp only [rank, h', ↓reduceDIte]
  exact Nat.find_spec h'

open Classical in
/-- A candidate of least layer, if there is a candidate. -/
private noncomputable def pick (deps : Set (IND S)) (I : FDChase.AtomSet S C V)
    (X : Set (Atom S (Term S C V))) : Option (Atom S (Term S C V)) :=
  if h : ∃ r, ∃ B ∈ cands deps X, rank deps I B = r then
    some (Classical.choose (Nat.find_spec h)) else none

private theorem pick_eq_none_iff {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {X : Set (Atom S (Term S C V))} : pick deps I X = none ↔ cands deps X = ∅ := by
  classical
  unfold pick
  split_ifs with h
  · simp only [false_iff]
    obtain ⟨r, B, hB, -⟩ := h
    exact Set.nonempty_iff_ne_empty.mp ⟨B, hB⟩
  · simp only [true_iff]
    exact Set.eq_empty_iff_forall_notMem.mpr fun B hB => h ⟨_, B, hB, rfl⟩

private theorem pick_spec {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {X : Set (Atom S (Term S C V))} {B : Atom S (Term S C V)} (h : pick deps I X = some B) :
    B ∈ cands deps X ∧ ∀ B' ∈ cands deps X, rank deps I B ≤ rank deps I B' := by
  classical
  unfold pick at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  obtain ⟨hB, hr⟩ := Classical.choose_spec (Nat.find_spec hex)
  refine ⟨hB, fun B' hB' => ?_⟩
  rw [hr]
  exact Nat.find_min' hex ⟨B', hB', rfl⟩

/-- The least-layer chase: add a candidate of least layer while there is one. -/
private noncomputable def seq (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    ℕ → Set (Atom S (Term S C V))
  | 0 => atomsOf I
  | n + 1 => match pick deps I (seq deps I n) with
    | some B => insert B (seq deps I n)
    | none => seq deps I n

private theorem seq_succ_of_pick {deps : Set (IND S)} {I : FDChase.AtomSet S C V} {n : ℕ}
    {B : Atom S (Term S C V)} (h : pick deps I (seq deps I n) = some B) :
    seq deps I (n + 1) = insert B (seq deps I n) := by
  simp only [seq, h]

private theorem step_seq_of_pick {deps : Set (IND S)} {I : FDChase.AtomSet S C V} {n : ℕ}
    {B : Atom S (Term S C V)} (h : pick deps I (seq deps I n) = some B) :
    Step deps (seq deps I n) (seq deps I (n + 1)) := by
  obtain ⟨σ, hσ, ū, happ, rfl⟩ := (pick_spec h).1
  exact ⟨σ, hσ, ū, happ, seq_succ_of_pick h⟩

private theorem seq_mono (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    Monotone (seq deps I) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases h : pick deps I (seq deps I n) with
  | none => simp only [seq, h]; exact le_rfl
  | some B => rw [seq_succ_of_pick h]; exact Set.subset_insert _ _

private theorem seq_subset_closure (deps : Set (IND S)) (I : FDChase.AtomSet S C V) :
    ∀ n, seq deps I n ⊆ closure deps I
  | 0 => atomsOf_subset_closure deps I
  | n + 1 => by
    cases h : pick deps I (seq deps I n) with
    | none => simp only [seq, h]; exact seq_subset_closure deps I n
    | some B =>
      rw [seq_succ_of_pick h]
      obtain ⟨σ, hσ, ū, ⟨hmem, -⟩, rfl⟩ := (pick_spec h).1
      exact Set.insert_subset (closure_isClosed deps I σ hσ ū (seq_subset_closure deps I n hmem))
        (seq_subset_closure deps I n)

/-- Every set of a chase sequence is finite. -/
private theorem sets_finite {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {sets : ℕ → Set (Atom S (Term S C V))} (h0 : sets 0 = atomsOf I) {n : ℕ}
    (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) : ∀ i ≤ n, (sets i).Finite := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact atomsOf_finite I
  | succ i ih =>
    intro hi
    obtain ⟨σ, -, ū, -, he⟩ := hstep i hi
    rw [he]
    exact (ih (Nat.le_of_succ_le hi)).insert _

/-- In a chase sequence each step adds a new atom, so the `i`-th set has at least `i` atoms. -/
private theorem le_ncard_sets {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {sets : ℕ → Set (Atom S (Term S C V))} (h0 : sets 0 = atomsOf I) {n : ℕ}
    (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) : ∀ i ≤ n, i ≤ (sets i).ncard := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    obtain ⟨σ, -, ū, ⟨-, hnot⟩, he⟩ := hstep i hi
    rw [he, Set.ncard_insert_of_notMem hnot (sets_finite h0 hstep i (Nat.le_of_succ_le hi))]
    exact Nat.succ_le_succ (ih (Nat.le_of_succ_le hi))

/-- **The chase for inclusion dependencies has a unique result.** Let `I` be a finite set of atoms
and `deps` a finite set of inclusion dependencies, each of arity at least one. Then

1. there is a finite chase sequence of `I` under `deps` if and only if there is no infinite one;
2. any two finite chase sequences have the same result;
3. any two infinite chase sequences have the same result; and
4. the result of every finite and of every infinite chase sequence is the least set of atoms that
   contains the atoms of `I` and contains `new(σ, ū)` whenever it contains `R(ū)`, for every
   `σ ∈ deps` with left-hand relation `R`.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 11.6 and the preceding discussion (pp. 80–81). -/
theorem chase_unique_result {deps : Set (IND S)} (hdeps : deps.Finite)
    (harg : ∀ σ ∈ deps, 0 < σ.arity) (I : FDChase.AtomSet S C V) :
    (Nonempty (FiniteChaseSequence deps I) ↔ ¬ Nonempty (InfiniteChaseSequence deps I)) ∧
      (∀ s s' : FiniteChaseSequence deps I, s.result = s'.result) ∧
      (∀ t t' : InfiniteChaseSequence deps I, t.result = t'.result) ∧
      (∀ s : FiniteChaseSequence deps I,
        IsLeast {X | atomsOf I ⊆ X ∧ IsClosed deps X} s.result) ∧
      ∀ t : InfiniteChaseSequence deps I,
        IsLeast {X | atomsOf I ⊆ X ∧ IsClosed deps X} t.result := by
  have hleast : IsLeast {X | atomsOf I ⊆ X ∧ IsClosed deps X} (closure deps I) :=
    ⟨⟨atomsOf_subset_closure deps I, closure_isClosed deps I⟩,
      fun X hX => closure_subset hX.1 hX.2⟩
  refine ⟨⟨?_, ?_⟩, fun s s' => by rw [s.result_eq_closure, s'.result_eq_closure],
    fun t t' => by rw [t.result_eq_closure, t'.result_eq_closure],
    fun s => by rw [s.result_eq_closure]; exact hleast,
    fun t => by rw [t.result_eq_closure]; exact hleast⟩
  · -- A finite result makes the closure finite; an infinite sequence would outgrow it.
    rintro ⟨s⟩ ⟨t⟩
    have hfin : (closure deps I).Finite := by
      rw [← s.result_eq_closure]
      exact sets_finite s.sets_zero s.step s.length le_rfl
    set N := (closure deps I).ncard
    have h1 := le_ncard_sets t.sets_zero (n := N + 1) (fun j _ => t.step j) (N + 1) le_rfl
    have h2 : (t.sets (N + 1)).ncard ≤ N := Set.ncard_le_ncard
      (sets_subset_closure t.sets_zero (n := N + 1) (fun j _ => t.step j) (N + 1) le_rfl) hfin
    omega
  · -- Run the least-layer chase: it gets stuck or it is fair.
    intro hno
    by_cases hstuck : ∃ n, pick deps I (seq deps I n) = none
    · classical
      refine ⟨⟨harg, Nat.find hstuck, seq deps I, rfl, fun i hi => ?_, ?_⟩⟩
      · cases h : pick deps I (seq deps I i) with
        | none => exact absurd h (Nat.find_min hstuck hi)
        | some B => exact step_seq_of_pick h
      · intro σ hσ ū hū
        by_contra hnot
        have hc := pick_eq_none_iff.mp (Nat.find_spec hstuck)
        exact (Set.eq_empty_iff_forall_notMem.mp hc) _ ⟨σ, hσ, ū, ⟨hū, hnot⟩, rfl⟩
    · push Not at hstuck
      exfalso
      apply hno
      have hsome : ∀ n, ∃ B, pick deps I (seq deps I n) = some B := fun n =>
        Option.ne_none_iff_exists'.mp (hstuck n)
      choose B hB using hsome
      refine ⟨⟨harg, seq deps I, rfl, fun i => step_seq_of_pick (hB i), ?_⟩⟩
      intro i σ hσ ū hū
      by_contra hne
      push Not at hne
      have hnot_i : newAtom σ ū ∉ seq deps I i := fun h =>
        hne (i + 1) (Nat.lt_succ_self i) (seq_mono deps I (Nat.le_succ i) h)
      have hcand : ∀ m, newAtom σ ū ∈ cands deps (seq deps I (i + m)) := fun m =>
        ⟨σ, hσ, ū, ⟨seq_mono deps I (Nat.le_add_right i m) hū, fun h => by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact hnot_i h
          · exact hne (i + m) (by omega) h⟩, rfl⟩
      set r := rank deps I (newAtom σ ū)
      have hmemr : ∀ m, B (i + m) ∈ layer deps I r := by
        intro m
        obtain ⟨hBc, hmin⟩ := pick_spec (hB (i + m))
        have hcl : B (i + m) ∈ closure deps I := by
          obtain ⟨τ, hτ, v, ⟨hv, -⟩, he⟩ := hBc
          rw [he]
          exact closure_isClosed deps I τ hτ v (seq_subset_closure deps I _ hv)
        exact layer_mono deps I (hmin _ (hcand m)) (mem_layer_rank hcl)
      have hinj : Function.Injective fun m => B (i + m) := by
        intro m m' hmm
        by_contra hne'
        have key : ∀ a b, a < b → B (i + a) ≠ B (i + b) := by
          intro a b hab he
          obtain ⟨τ, -, v, ⟨-, hnotin⟩, hbe⟩ := (pick_spec (hB (i + b))).1
          have hin : B (i + a) ∈ seq deps I (i + b) := by
            have := seq_mono deps I (show i + a + 1 ≤ i + b by omega)
            rw [seq_succ_of_pick (hB (i + a))] at this
            exact this (Set.mem_insert _ _)
          rw [he, hbe] at hin
          exact hnotin hin
        rcases lt_or_gt_of_ne hne' with h | h
        · exact key m m' h hmm
        · exact key m' m h hmm.symm
      exact Set.infinite_range_of_injective hinj
        ((layer_finite hdeps I r).subset (Set.range_subset_iff.mpr hmemr))

end Cslib.Databases.INDChase
