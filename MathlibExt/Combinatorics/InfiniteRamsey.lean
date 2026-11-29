/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionCalculus
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Monotone.Basic

/-!
# Infinite Ramsey theorem

The proof is by induction on the size of the finite subsets. At each step of the
successor case we pick a point and thin the remaining infinite set so that adding
that point to a subset of the previous arity always gives the same color.
-/

namespace MetaMathlibExt

/-- For a coloring of all finite subsets with a finite palette and any infinite set `X`,
there is an infinite `Y ⊆ X` on which all `k`-element subsets have the same color. At `k = 0`,
the only such finite subset is `∅`, so `Y = X` works. The positive-arity case is the infinite
Ramsey theorem (R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, §9.1, Theorem 9.1.2). -/
public theorem infinite_ramsey {α ι : Type*} [Finite ι] {X : Set α} (hX : X.Infinite)
    (k : ℕ) (χ : Finset α → ι) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∃ c, IsHomogeneousFor k χ Y c := by
  classical
  induction k generalizing X χ with
  | zero =>
    refine ⟨X, Set.Subset.rfl, hX, χ ∅, ?_⟩
    intro s hs _
    rw [Finset.card_eq_zero.mp hs]
  | succ k ih =>
    let State := {U : Set α // U.Infinite ∧ U ⊆ X}
    have step (U : State) :
        ∃ x ∈ U.val, ∃ V : State, V.val ⊆ U.val \ {x} ∧ ∃ c : ι,
          IsHomogeneousFor k (fun s ↦ χ (insert x s)) V.val c := by
      obtain ⟨x, hx⟩ := U.property.1.nonempty
      obtain ⟨V, hVU, hV, c, hc⟩ :=
        ih (U.property.1.sdiff (Set.finite_singleton x)) (fun s ↦ χ (insert x s))
      exact ⟨x, hx, ⟨V, hV, fun _ hy ↦ U.property.2 (hVU hy).1⟩, hVU, c, hc⟩
    choose x hx next hnext col hcol using step
    -- The next set excludes the current point; all later points lie in that next set.
    let chain : ℕ → State := Nat.rec ⟨X, hX, Set.Subset.rfl⟩ (fun _ U ↦ next U)
    let A (m : ℕ) : Set α := (chain m).val
    let point (m : ℕ) : α := x (chain m)
    have hA : Antitone A := antitone_nat_of_succ_le fun m _ h ↦ (hnext (chain m) h).1
    have hlt {m l : ℕ} (h : m < l) : point m ≠ point l := by
      have hm : point l ∈ A (m + 1) := hA (Nat.succ_le_of_lt h) (hx (chain l))
      exact fun e ↦ (hnext (chain m) hm).2 (Set.mem_singleton_iff.mpr e.symm)
    have hinj : Function.Injective point := by
      intro m l h
      rcases lt_trichotomy m l with hml | rfl | hlm
      · exact (hlt hml h).elim
      · rfl
      · exact (hlt hlm h.symm).elim
    let color (m : ℕ) : ι := col (chain m)
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
    let I : Set ℕ := color ⁻¹' {c}
    have hI : I.Infinite := Set.infinite_coe_iff.mp hc
    refine ⟨point '' I, ?_, hI.image hinj.injOn, c, ?_⟩
    · rintro _ ⟨m, _, rfl⟩
      exact (chain m).property.2 (hx (chain m))
    · intro s hcard hs
      have hex : ∃ m, m ∈ I ∧ point m ∈ s := by
        have hpos : 0 < s.card := by rw [hcard]; exact Nat.succ_pos k
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨m, hm, rfl⟩ := hs ha
        exact ⟨m, hm, ha⟩
      -- The least index of this subset gives its color; the other points lie in its tail.
      let m := Nat.find hex
      have hm := Nat.find_spec hex
      have htail : (↑(s.erase (point m)) : Set α) ⊆ A (m + 1) := by
        intro y hy
        obtain ⟨hne, hys⟩ := Finset.mem_erase.mp hy
        obtain ⟨l, hl, rfl⟩ := hs hys
        have hml : m < l := lt_of_le_of_ne (Nat.find_min' hex ⟨hl, hys⟩)
          (fun e ↦ hne (congrArg point e.symm))
        exact hA (Nat.succ_le_of_lt hml) (hx (chain l))
      have herase : (s.erase (point m)).card = k :=
        Nat.add_right_cancel ((Finset.card_erase_add_one hm.2).trans hcard)
      calc
        χ s = χ (insert (point m) (s.erase (point m))) :=
          congrArg χ (Finset.insert_erase hm.2).symm
        _ = color m := hcol (chain m) _ herase htail
        _ = c := hm.1

/-- For a finite coloring defined only on the `k`-element subsets of an infinite set `X`,
there is an infinite `Y ⊆ X` on whose `k`-element subsets the coloring is constant.

For positive `k` this is the formulation in R. Diestel, *Graph Theory*, 5th ed., Springer,
2017, §9.1, Theorem 9.1.2. For `k = 0`, only the empty subset is colored. -/
public theorem infinite_ramsey_subsets {α ι : Type*} [Finite ι] {X : Set α} (hX : X.Infinite)
    {k : ℕ} (χ : {s : Finset α // s.card = k ∧ (↑s : Set α) ⊆ X} → ι) :
    ∃ Y : Set α, Y ⊆ X ∧ Y.Infinite ∧ ∃ c : ι, ∀ s, (↑s.1 : Set α) ⊆ Y → χ s = c := by
  classical
  obtain ⟨s₀, hs₀X, hs₀card⟩ := hX.exists_subset_card_eq k
  let extend (s : Finset α) : ι :=
    if hs : s.card = k ∧ (↑s : Set α) ⊆ X then χ ⟨s, hs⟩
    else χ ⟨s₀, hs₀card, hs₀X⟩
  obtain ⟨Y, hYX, hY, c, hc⟩ := infinite_ramsey hX k extend
  refine ⟨Y, hYX, hY, c, ?_⟩
  intro s hs
  simpa only [extend, dite_eq_left s.property] using hc s.val s.property.1 hs

end MetaMathlibExt
