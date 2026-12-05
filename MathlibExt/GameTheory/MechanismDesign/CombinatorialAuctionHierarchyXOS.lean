/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# XOS valuations of bundles

For valuations `v : Finset M → ℝ` of bundles of goods:

* `IsXOS v` says that each bundle has a nonnegative additive clause that is bounded above by
  `v` on every bundle and equals `v` on that bundle. XOS valuations are normalized and
  monotone (`IsXOS.map_empty`, `IsXOS.monotone`).
* `isXOS_iff_eq_sup'`: over a finite set of goods, `v` is XOS iff it is the maximum of a finite
  nonempty family of nonnegative additive clauses.
* `isXOS_of_diminishing_marginal`: a normalized monotone valuation with diminishing marginal
  values, `v (insert j T) - v T ≤ v (insert j S) - v S` whenever `S ⊆ T` and `j ∉ T`, is XOS.
  The proof chooses a supporting clause for `S` by taking marginal values along an ordering of
  `S` and assigning zero to goods outside `S`. Other supporting clauses need not vanish there.
* `IsXOS.subadditive`: an XOS valuation is subadditive, also for overlapping bundles.

Diminishing marginal values are stated as an explicit inequality rather than through a new
predicate.

## References

* Benny Lehmann, Daniel Lehmann and Noam Nisan, "Combinatorial auctions with decreasing
  marginal utilities", arXiv:cs/0202015v2, 2002: §3.2 and Theorems 4 and 6.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

variable {M : Type*}

/-- **XOS valuations.** Every bundle `S` has a supporting
nonnegative additive clause `w`: its sum on any bundle is at most the value of that bundle,
and its sum on `S` is the value of `S`. Over a finite set of goods this is the same as being
the maximum of a finite nonempty family of nonnegative additive clauses (`isXOS_iff_eq_sup'`).
Source: Lehmann, Lehmann and Nisan, arXiv:cs/0202015v2, §3.2, item 5. -/
def IsXOS (v : Finset M → ℝ) : Prop :=
  ∀ S : Finset M, ∃ w : M → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ T : Finset M, ∑ j ∈ T, w j ≤ v T) ∧
    ∑ j ∈ S, w j = v S

/-- An XOS valuation is normalized. -/
theorem IsXOS.map_empty {v : Finset M → ℝ} (h : IsXOS v) : v ∅ = 0 := by
  obtain ⟨w, -, -, hS⟩ := h ∅
  simpa using hS.symm

/-- An XOS valuation is monotone. -/
theorem IsXOS.monotone {v : Finset M → ℝ} (h : IsXOS v) : Monotone v := by
  intro S T hST
  obtain ⟨w, hw0, hwle, hS⟩ := h S
  rw [← hS]
  exact (sum_le_sum_of_subset_of_nonneg hST fun j _ _ => hw0 j).trans (hwle T)

/-- **XOS valuations are maxima of finitely many nonnegative additive clauses.** Over a finite
set of goods, `v` is XOS iff it is the pointwise maximum of a finite nonempty family `W` of
nonnegative additive clauses. -/
theorem isXOS_iff_eq_sup' [Finite M] {v : Finset M → ℝ} :
    IsXOS v ↔ ∃ (W : Finset (M → ℝ)) (hW : W.Nonempty), (∀ w ∈ W, ∀ j, 0 ≤ w j) ∧
      ∀ S : Finset M, v S = W.sup' hW fun w => ∑ j ∈ S, w j := by
  classical
  let _ := Fintype.ofFinite M
  constructor
  · intro h
    choose w hw0 hwle hweq using h
    refine ⟨univ.image w, univ_nonempty.image w, ?_, fun S => ?_⟩
    · intro u hu
      obtain ⟨T, -, rfl⟩ := mem_image.1 hu
      exact hw0 T
    · refine le_antisymm ?_ (sup'_le _ _ fun u hu => ?_)
      · exact le_sup'_of_le _ (mem_image_of_mem w (mem_univ S)) (hweq S).ge
      · obtain ⟨T, -, rfl⟩ := mem_image.1 hu
        exact hwle T S
  · rintro ⟨W, hW, hW0, hv⟩ S
    obtain ⟨w, hwW, hwS⟩ := exists_mem_eq_sup' hW fun w => ∑ j ∈ S, w j
    refine ⟨w, hW0 w hwW, fun T => ?_, by rw [hv S, hwS]⟩
    rw [hv T]
    exact le_sup' (fun w => ∑ j ∈ T, w j) hwW

variable [DecidableEq M]

/-- **Normalized monotone valuations with diminishing marginal values are XOS.** Each bundle
has a nonnegative additive clause that is bounded by `v` on every bundle and attains `v` on the
given bundle.

Proof sketch: order the goods of `S` and use their marginal values along this order, assigning
zero outside `S`. This particular clause sums to `v S` by telescoping. On any `T`, diminishing
marginal values bound its sum by `v (T ∩ S) ≤ v T`.
Source: Lehmann, Lehmann and Nisan, arXiv:cs/0202015v2, Theorem 6, part 3. -/
theorem isXOS_of_diminishing_marginal {v : Finset M → ℝ} (hv0 : v ∅ = 0)
    (hmono : Monotone v)
    (hv : ∀ S T : Finset M, ∀ j, S ⊆ T → j ∉ T → v (insert j T) - v T ≤ v (insert j S) - v S) :
    IsXOS v := by
  have key : ∀ S : Finset M, ∃ w : M → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j ∉ S, w j = 0) ∧
      (∀ T ⊆ S, ∑ j ∈ T, w j ≤ v T) ∧ ∑ j ∈ S, w j = v S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun T hT => ?_, by simp [hv0]⟩
      rw [subset_empty.1 hT]; simp [hv0]
    | insert a S haS ih =>
      obtain ⟨w, hw0, hwout, hwle, hweq⟩ := ih
      refine ⟨Function.update w a (v (insert a S) - v S), fun j => ?_, fun j hj => ?_,
        fun T hT => ?_, ?_⟩
      · rcases eq_or_ne j a with rfl | hja
        · simpa using hmono (subset_insert j S)
        · simpa [hja] using hw0 j
      · have hja : j ≠ a := fun h => hj (h ▸ mem_insert_self a S)
        rw [Function.update_of_ne hja]
        exact hwout j fun h => hj (mem_insert_of_mem h)
      · by_cases haT : a ∈ T
        · have hT0 : T.erase a ⊆ S := fun k hk => by
            rcases mem_insert.1 (hT (mem_of_mem_erase hk)) with h | h
            · exact absurd h (ne_of_mem_erase hk)
            · exact h
          have hsum : ∑ j ∈ T, Function.update w a (v (insert a S) - v S) j =
              (v (insert a S) - v S) + ∑ j ∈ T.erase a, w j := by
            rw [← add_sum_erase T _ haT, Function.update_self]
            congr 1
            refine sum_congr rfl fun k hk => ?_
            rw [Function.update_of_ne (ne_of_mem_erase hk)]
          have hmarg := hv (T.erase a) S a hT0 haS
          rw [insert_erase haT] at hmarg
          have hle := hwle _ hT0
          linarith
        · have hTS : T ⊆ S := fun k hk => by
            rcases mem_insert.1 (hT hk) with h | h
            · exact absurd (h ▸ hk) haT
            · exact h
          have hsum : ∑ j ∈ T, Function.update w a (v (insert a S) - v S) j =
              ∑ j ∈ T, w j := by
            refine sum_congr rfl fun k hk => ?_
            rw [Function.update_of_ne fun h : k = a => haT (h ▸ hk)]
          rw [hsum]
          exact hwle T hTS
      · rw [sum_insert haS, Function.update_self]
        have hsum : ∑ j ∈ S, Function.update w a (v (insert a S) - v S) j = ∑ j ∈ S, w j := by
          refine sum_congr rfl fun k hk => ?_
          rw [Function.update_of_ne fun h : k = a => haS (h ▸ hk)]
        rw [hsum, hweq]
        ring
  intro S
  obtain ⟨w, hw0, hwout, hwle, hweq⟩ := key S
  refine ⟨w, hw0, fun T => ?_, hweq⟩
  have hsum : ∑ j ∈ T ∩ S, w j = ∑ j ∈ T, w j :=
    sum_subset inter_subset_left fun k hkT hk =>
      hwout k fun hkS => hk (mem_inter.2 ⟨hkT, hkS⟩)
  rw [← hsum]
  exact (hwle _ inter_subset_right).trans (hmono inter_subset_left)

/-- **XOS valuations are subadditive.** The supporting clause of `S ∪ T` sums on `S ∪ T` to at
most its sums on `S` and on `T` together, since it is nonnegative on `S ∩ T`.
Source: Lehmann, Lehmann and Nisan, arXiv:cs/0202015v2, Theorem 4 and Theorem 6, part 4. -/
theorem IsXOS.subadditive {v : Finset M → ℝ} (h : IsXOS v) (S T : Finset M) :
    v (S ∪ T) ≤ v S + v T := by
  obtain ⟨w, hw0, hwle, hweq⟩ := h (S ∪ T)
  have hui := sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  have hinter : 0 ≤ ∑ j ∈ S ∩ T, w j := sum_nonneg fun j _ => hw0 j
  linarith [hwle S, hwle T]

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
