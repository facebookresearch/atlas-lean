/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.RemainderLift.Translations
public import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic

/-!
# Countable coordinates allow arbitrary translation masks
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace OnePoint
open scoped Topology OnePoint symmDiff
namespace Topology.VietorisLift

variable {D : Type*}
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

private lemma low_finite (e : D ↪ ℕ) (T : Set D) (n : ℕ) : {d ∈ T | e d < n}.Finite :=
  ((finite_lt_nat n).preimage e.injective.injOn).subset (fun _ hd => hd.2)
private abbrev low (e : D ↪ ℕ) (T : Set D) (n : ℕ) : Finset D := (low_finite e T n).toFinset

private def toggle (e : D ↪ ℕ) (T : Set D) (F : Finset D) : Finset D := by
  classical exact F ∆ low e T (F.sup e)

private lemma same_height (e : D ↪ ℕ) (T : Set D) (F : Finset D) :
    (toggle e T F).sup e = F.sup e := by
  classical
  apply le_antisymm
  · apply Finset.sup_le; intro d hd
    rcases Finset.mem_symmDiff.mp (show d ∈ F ∆ low e T (F.sup e) from hd) with h | h
    · exact Finset.le_sup h.1
    · exact ((low_finite ..).mem_toFinset.mp h.1).2.le
  · rcases F.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨d, hd, eq⟩ := Finset.sup_mem_of_nonempty ne (f := e)
    rw [← eq]; apply Finset.le_sup
    apply Finset.mem_symmDiff.mpr <| Or.inl ⟨hd, ?_⟩
    exact fun h => (lt_irrefl (F.sup e)) (eq ▸ ((low_finite ..).mem_toFinset.mp h).2)

private lemma toggle_twice (e : D ↪ ℕ) (T : Set D) : Involutive (toggle e T) := by
  classical
  intro F; change toggle e T F ∆ low e T ((toggle e T F).sup e) = F
  rw [same_height]; simp [toggle]

private lemma finite_labels {s : Set D} (h : s.Finite) : {F : Finset D | (F : Set D) ⊆ s}.Finite :=
  h.finite_subsets.preimage Finset.coe_injective.injOn

/-- **On a countable base every bit translation has an involutive finite-label approximation.**
For any set of bits to be flipped on a countable base, there is an involutive permutation of
finite subsets that agrees with the flip of their characteristic functions up to finitely
many exceptional finite subsets at each individual coordinate.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem countable_toggle [Countable D] (T : Set D) :
    ∃ π : Equiv.Perm (Finset D), Involutive π ∧ ∀ d, (errors (flip T) π d).Finite := by
  classical
  obtain ⟨g, inj⟩ := Countable.exists_injective_nat D
  let e : D ↪ ℕ := ⟨g, inj⟩
  let f := toggle e T
  refine ⟨⟨f, f, toggle_twice e T, toggle_twice e T⟩, toggle_twice e T, fun d => ?_⟩
  let S := {k : D | e k ≤ e d}
  have few : S.Finite := (finite_le_nat (e d)).preimage e.injective.injOn
  apply (finite_labels few).subset
  intro F bad k hk; by_contra high
  have above : ∃ x ∈ F, e d < e x := ⟨k, hk, lt_of_not_ge high⟩
  apply bad; change bits (F ∆ low e T (F.sup e)) d = flip T (bits F) d
  by_cases ht : d ∈ T <;> by_cases hf : d ∈ F <;>
    simp [bits, Set.boolIndicator, flip, Set.mem_symmDiff, low, ht, hf, above]

end Topology.VietorisLift
