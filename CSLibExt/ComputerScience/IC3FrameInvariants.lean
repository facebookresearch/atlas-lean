/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.InductiveInvariant
public import Mathlib.Data.Set.Basic
public import Mathlib.Basic.Finite.Defs

/-!
# Frame invariants of IC3

`Cslib.LTS.ic3FramesInv` specifies the frame invariants. `Cslib.LTS.ic3Strengthen`,
`Cslib.LTS.ic3Propagate`, and `Cslib.LTS.ic3NewFrame` specify the three frame rules.
`Cslib.LTS.ic3FramesInv_iff`, `Cslib.LTS.ic3Strengthen_iff`, `Cslib.LTS.ic3Propagate_iff`,
and `Cslib.LTS.ic3NewFrame_iff` unfold those predicates for importers.

## Main results

`Cslib.LTS.ic3_frameInvariants_preservation_convergence` gives the two initial
counterexample checks, preservation by all three rules, and safety at convergence.
The `Cslib.LTS.ic3FramesInv_iff`, `Cslib.LTS.ic3Strengthen_iff`,
`Cslib.LTS.ic3Propagate_iff`, and `Cslib.LTS.ic3NewFrame_iff` lemmas expose the
predicate bodies.

Source: A. R. Bradley, *SAT-based model checking without unrolling*, VMCAI 2011, LNCS 6538,
Springer, 2011, §4 and §6 (Listing 1.1, assertion A), for finite propositional transition
systems whose rules add clauses and which test clause-set equality of adjacent frames; the
statement here allows any set of states `c` and equality of frames as sets.
-/

public section

namespace Cslib.LTS

def ic3FramesInv {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) : Prop :=
  F 0 = initial ∧
  (∀ (i : ℕ), i < k → F i ⊆ F (i + 1)) ∧
  (∀ (i : ℕ), i < k → F i ⊆ safe) ∧
  (∀ (i : ℕ), i < k → ∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ F (i + 1))

def ic3Strengthen {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  ∃ (i : ℕ) (c : Set State),
    1 ≤ i ∧ i ≤ k ∧
    (∃ s a t, s ∈ F i ∧ lts.Tr s a t ∧ t ∉ safe ∧ s ∉ c) ∧
    initial ⊆ c ∧
    (∀ s a t, s ∈ (F (i - 1) ∩ c) → lts.Tr s a t → t ∈ c) ∧
    (∀ (j : ℕ), 1 ≤ j → j ≤ i → F' j = F j ∩ c) ∧
    (∀ (j : ℕ), ¬(1 ≤ j ∧ j ≤ i) → F' j = F j)

def ic3Propagate {State Label : Type*} (lts : Cslib.LTS State Label)
    (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  ∃ (i : ℕ) (c : Set State),
    i < k ∧ F i ⊆ c ∧
    (∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ c) ∧
    F' (i + 1) = F (i + 1) ∩ c ∧
    (∀ (j : ℕ), j ≠ i + 1 → F' j = F j)

def ic3NewFrame {State Label : Type*} (lts : Cslib.LTS State Label)
    (safe : Set State) (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  F k ⊆ safe ∧
  (∀ s a t, s ∈ F k → lts.Tr s a t → t ∈ safe) ∧
  F' (k + 1) = safe ∧
  (∀ (j : ℕ), j ≤ k → F' j = F j)

public theorem ic3FramesInv_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) :
    lts.ic3FramesInv initial safe k F ↔
      (F 0 = initial ∧
      (∀ (i : ℕ), i < k → F i ⊆ F (i + 1)) ∧
      (∀ (i : ℕ), i < k → F i ⊆ safe) ∧
      (∀ (i : ℕ), i < k → ∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ F (i + 1))) :=
  Iff.rfl

public theorem ic3Strengthen_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F F' : ℕ → Set State) :
    lts.ic3Strengthen initial safe k F F' ↔
      ∃ (i : ℕ) (c : Set State),
        1 ≤ i ∧ i ≤ k ∧
        (∃ s a t, s ∈ F i ∧ lts.Tr s a t ∧ t ∉ safe ∧ s ∉ c) ∧
        initial ⊆ c ∧
        (∀ s a t, s ∈ (F (i - 1) ∩ c) → lts.Tr s a t → t ∈ c) ∧
        (∀ (j : ℕ), 1 ≤ j → j ≤ i → F' j = F j ∩ c) ∧
        (∀ (j : ℕ), ¬(1 ≤ j ∧ j ≤ i) → F' j = F j) :=
  Iff.rfl

public theorem ic3Propagate_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (k : ℕ) (F F' : ℕ → Set State) :
    lts.ic3Propagate k F F' ↔
      ∃ (i : ℕ) (c : Set State),
        i < k ∧ F i ⊆ c ∧
        (∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ c) ∧
        F' (i + 1) = F (i + 1) ∩ c ∧
        (∀ (j : ℕ), j ≠ i + 1 → F' j = F j) :=
  Iff.rfl

public theorem ic3NewFrame_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (safe : Set State) (k : ℕ) (F F' : ℕ → Set State) :
    lts.ic3NewFrame safe k F F' ↔
      (F k ⊆ safe ∧
      (∀ s a t, s ∈ F k → lts.Tr s a t → t ∈ safe) ∧
      F' (k + 1) = safe ∧
      (∀ (j : ℕ), j ≤ k → F' j = F j)) :=
  Iff.rfl

private theorem ic3FramesInv_mono {State : Type*} (k : ℕ) (F : ℕ → Set State)
    (hchain : ∀ (i : ℕ), i < k → F i ⊆ F (i + 1)) {a b : ℕ} (hab : a ≤ b)
    (hbk : b ≤ k) : F a ⊆ F b := by
  induction b, hab using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ b hab ih => exact (ih (by omega)).trans (hchain b (by omega))

private theorem ic3FramesInv_strengthen {State Label : Type*}
    (lts : Cslib.LTS State Label) (initial safe : Set State) (k : ℕ)
    (F F' : ℕ → Set State) (hF : lts.ic3FramesInv initial safe k F)
    (h : lts.ic3Strengthen initial safe k F F') :
    lts.ic3FramesInv initial safe k F' := by
  rcases hF with ⟨hzero, hchain, hsafe, hstep⟩
  rcases h with ⟨i, c, hi, hik, _, hinit, hclosed, hcut, hkeep⟩
  have hsub (j : ℕ) : F' j ⊆ F j := by
    by_cases hj : 1 ≤ j ∧ j ≤ i
    · rw [hcut j hj.1 hj.2]
      exact Set.inter_subset_left
    · rw [hkeep j hj]
  have hc (j : ℕ) (hj : j ≤ i) : F' j ⊆ c := by
    by_cases hz : j = 0
    · subst j
      rw [hkeep 0 (by omega), hzero]
      exact hinit
    · rw [hcut j (by omega) hj]
      exact Set.inter_subset_right
  refine ⟨(hkeep 0 (by omega)).trans hzero, ?_, ?_, ?_⟩
  · intro j hj s hs
    have ht := hchain j hj (hsub j hs)
    by_cases hji : j + 1 ≤ i
    · rw [hcut (j + 1) (by omega) hji]
      exact ⟨ht, hc j (by omega) hs⟩
    · rw [hkeep (j + 1) (by omega)]
      exact ht
  · intro j hj
    exact (hsub j).trans (hsafe j hj)
  · intro j hj s a t hs hst
    have ht := hstep j hj s a t (hsub j hs) hst
    by_cases hji : j + 1 ≤ i
    · rw [hcut (j + 1) (by omega) hji]
      exact ⟨ht, hclosed s a t
        ⟨ic3FramesInv_mono k F hchain (by omega) (by omega) (hsub j hs),
          hc j (by omega) hs⟩ hst⟩
    · rw [hkeep (j + 1) (by omega)]
      exact ht

private theorem ic3FramesInv_propagate {State Label : Type*}
    (lts : Cslib.LTS State Label) (initial safe : Set State) (k : ℕ)
    (F F' : ℕ → Set State) (hF : lts.ic3FramesInv initial safe k F)
    (h : lts.ic3Propagate k F F') : lts.ic3FramesInv initial safe k F' := by
  rcases hF with ⟨hzero, hchain, hsafe, hstep⟩
  rcases h with ⟨i, c, _, hinc, hclosed, hcut, hkeep⟩
  have hsub (j : ℕ) : F' j ⊆ F j := by
    by_cases hj : j = i + 1
    · rw [hj, hcut]
      exact Set.inter_subset_left
    · rw [hkeep j hj]
  refine ⟨(hkeep 0 (by omega)).trans hzero, ?_, ?_, ?_⟩
  · intro j hj s hs
    have ht := hchain j hj (hsub j hs)
    by_cases hji : j = i
    · subst j
      rw [hcut]
      exact ⟨ht, hinc (hsub i hs)⟩
    · rw [hkeep (j + 1) (by omega)]
      exact ht
  · intro j hj
    exact (hsub j).trans (hsafe j hj)
  · intro j hj s a t hs hst
    have ht := hstep j hj s a t (hsub j hs) hst
    by_cases hji : j = i
    · subst j
      rw [hcut]
      exact ⟨ht, hclosed s a t (hsub i hs) hst⟩
    · rw [hkeep (j + 1) (by omega)]
      exact ht

private theorem ic3FramesInv_newFrame {State Label : Type*}
    (lts : Cslib.LTS State Label) (initial safe : Set State) (k : ℕ)
    (F F' : ℕ → Set State) (hF : lts.ic3FramesInv initial safe k F)
    (h : lts.ic3NewFrame safe k F F') : lts.ic3FramesInv initial safe (k + 1) F' := by
  rcases hF with ⟨hzero, hchain, hsafe, hstep⟩
  rcases h with ⟨hksafe, hkstep, hnew, hkeep⟩
  refine ⟨(hkeep 0 (by omega)).trans hzero, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j < k
    · rw [hkeep j (by omega), hkeep (j + 1) (by omega)]
      exact hchain j hjk
    · have heq : j = k := by omega
      subst j
      rw [hkeep k (by omega), hnew]
      exact hksafe
  · intro j hj
    rw [hkeep j (by omega)]
    by_cases hjk : j < k
    · exact hsafe j hjk
    · have heq : j = k := by omega
      subst j
      exact hksafe
  · intro j hj s a t hs hst
    rw [hkeep j (by omega)] at hs
    by_cases hjk : j < k
    · rw [hkeep (j + 1) (by omega)]
      exact hstep j hjk s a t hs hst
    · have heq : j = k := by omega
      subst j
      rw [hnew]
      exact hkstep s a t hs hst

/-- **Frame invariants of IC3.** Let `lts` be a labelled transition system with finitely many
states, initial states `initial` and safe states `safe` (transition images are over all labels).
Either some `initial` state lies outside `safe` (counterexample of length `0`), or some one-step
successor of `initial` lies outside `safe` (counterexample of length `1`), or both length-`0` and
length-`1` checks succeed. When both succeed and frames `F 0, …, F k` satisfy the frame
invariants (`ic3FramesInv`: `F 0 = initial`, `F i ⊆ F (i + 1)`, `F i ⊆ safe`, and successors of
`F i` in `F (i + 1)`, all for `i < k`), each IC3 rule preserves them: strengthening
(`ic3Strengthen`) intersects `F 1, …, F i`, for some `1 ≤ i ≤ k`, with a set of states `c` that
contains `initial`, contains every successor of a state of `F (i - 1) ∩ c`, and excludes some
state of `F i` that has a successor outside `safe`; propagation (`ic3Propagate`) intersects
`F (i + 1)`, for some `i < k`, with a set of states `c` that contains `F i` and every successor
of a state of `F i`; adding a frame (`ic3NewFrame`) keeps `F 0, …, F k` and sets
`F (k + 1) = safe` once `F k` and its successors lie in `safe`, after which the invariants hold
for `F 0, …, F (k + 1)`. Moreover, if `F i = F (i + 1)` for some `i < k`, then `F i` is inductive
from `initial` (`Cslib.LTS.InductiveFrom`), `F i ⊆ safe`, and every state reachable from
`initial` (`Cslib.LTS.reachableFrom`) lies in `safe`.

Source: A. R. Bradley, *SAT-based model checking without unrolling*, VMCAI 2011, LNCS 6538,
Springer, 2011, §4 and §6 (Listing 1.1, assertion A), for finite propositional transition
systems whose rules add clauses and which test clause-set equality of adjacent frames; the
statement here allows any set of states `c` and equality of frames as sets. -/
public theorem ic3_frameInvariants_preservation_convergence
    {State Label : Type*} (lts : Cslib.LTS State Label) [Finite State]
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) :
    (∃ s, s ∈ initial ∧ s ∉ safe) ∨
    (∃ s a t, s ∈ initial ∧ lts.Tr s a t ∧ t ∉ safe) ∨
    ((initial ⊆ safe) ∧
     (∀ s a t, s ∈ initial → lts.Tr s a t → t ∈ safe) ∧
     (lts.ic3FramesInv initial safe k F →
       (∀ (F' : ℕ → Set State),
         lts.ic3Strengthen initial safe k F F' → lts.ic3FramesInv initial safe k F') ∧
       (∀ (F' : ℕ → Set State),
         lts.ic3Propagate k F F' → lts.ic3FramesInv initial safe k F') ∧
       (∀ (F' : ℕ → Set State),
         lts.ic3NewFrame safe k F F' → lts.ic3FramesInv initial safe (k + 1) F') ∧
       (∀ (i : ℕ), i < k → F i = F (i + 1) →
         lts.InductiveFrom initial (F i) ∧ F i ⊆ safe ∧ lts.reachableFrom initial ⊆ safe)))
    := by
  classical
  by_cases hzero : ∃ s, s ∈ initial ∧ s ∉ safe
  · exact Or.inl hzero
  by_cases hone : ∃ s a t, s ∈ initial ∧ lts.Tr s a t ∧ t ∉ safe
  · exact Or.inr (Or.inl hone)
  have hinit : initial ⊆ safe := by
    intro s hs
    by_contra hns
    exact hzero ⟨s, hs, hns⟩
  have hstep : ∀ s a t, s ∈ initial → lts.Tr s a t → t ∈ safe := by
    intro s a t hs hst
    by_contra hnt
    exact hone ⟨s, a, t, hs, hst, hnt⟩
  refine Or.inr (Or.inr ⟨hinit, hstep, ?_⟩)
  intro hF
  refine ⟨fun F' => ic3FramesInv_strengthen lts initial safe k F F' hF,
    fun F' => ic3FramesInv_propagate lts initial safe k F F' hF,
    fun F' => ic3FramesInv_newFrame lts initial safe k F F' hF, ?_⟩
  intro i hi heq
  have hJ : lts.InductiveFrom initial (F i) := by
    refine ⟨?_, ?_⟩
    · rw [← hF.1]
      exact ic3FramesInv_mono k F hF.2.1 (Nat.zero_le i) (by omega)
    · intro s a t hst hs
      rw [heq]
      exact hF.2.2.2 i hi s a t hs hst
  exact ⟨hJ, hF.2.2.1 i hi,
    (lts.reachableFrom_subset_of_inductive hJ).trans (hF.2.2.1 i hi)⟩

end Cslib.LTS
