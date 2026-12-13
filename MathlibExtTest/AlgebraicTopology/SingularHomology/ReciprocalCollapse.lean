/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ReciprocalCollapse
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic

/-! # Infinite-support windings and the failure of the quotient comparison -/

noncomputable section
open Set Function unitInterval ReciprocalCollapse AlgebraicTopology
namespace ReciprocalCollapseTest

-- The end and every reciprocal give the same point; an interior gap point does not.
private def inside : I := ⟨3/4, by norm_num⟩
private lemma outsideMarks : inside ∉ marks := by
  rintro (h | ⟨n,h⟩)
  · have := congrArg Subtype.val h; norm_num [inside] at this
  · have he := congrArg Subtype.val h
    change 1 / ((n : ℝ) + 1) = 3 / 4 at he
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [div_eq_iff hpos.ne'] at he; cases n <;> push_cast at he <;> linarith

example (n : ℕ) : Quotient.mk collapse (endpoint n) = Quotient.mk collapse 0 ∧
    Quotient.mk collapse inside ≠ Quotient.mk collapse 0 := by
  refine ⟨Quotient.sound (Or.inr ⟨Or.inr ⟨n,rfl⟩,Or.inl rfl⟩),?_⟩
  intro e; rcases Quotient.exact e with h|h
  · exact outsideMarks (Or.inl h)
  · exact outsideMarks h.1

-- Finite products and inverses of single-gap loops have eventually zero winding.
-- The loop traversing every gap lies outside the subgroup they generate, even AFTER
-- abelianizing. No assertion that the abelianization equals a product is used.
private def bounded :
    Subgroup (Group.Abelianization (FundamentalGroup (Quotient collapse) base)) where
  carrier := {x | ∃ N : ℕ, ∀ n ≥ N, winding n x = 1}
  one_mem' := ⟨0, fun _ _ => map_one _⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨max a b, fun n hn => by
      rw [map_mul, ha _ ((le_max_left ..).trans hn), hb _ ((le_max_right ..).trans hn), one_mul]⟩
  inv_mem' := by rintro x ⟨a,ha⟩; exact ⟨a,fun n hn => by rw [map_inv, ha _ hn, inv_one]⟩

example : selector univ ∉ Subgroup.closure (Set.range fun n : ℕ => selector {n}) := by
  classical
  have sub : Subgroup.closure (Set.range fun n : ℕ => selector {n}) ≤ bounded := by
    apply (Subgroup.closure_le bounded).mpr; rintro _ ⟨k,rfl⟩
    refine ⟨k+1,fun n hn => Multiplicative.toAdd.injective ?_⟩
    simp [winding_selector, show n ≠ k by omega]
  intro h; obtain ⟨N,hh⟩ := sub h
  have contradiction := congrArg Multiplicative.toAdd (hh N le_rfl)
  simp [winding_selector] at contradiction

-- Winding also sees negative values after taking inverses, not just the support.
example (k : ℕ) : (winding k ((selector {k})⁻¹ * selector ({k}ᶜ))).toAdd = -1 := by
  simp [winding_selector]

-- It is impossible even for a function from the relative group onto the quotient group
-- to be surjective, independently of which comparison homomorphism one might choose.
example (f : ((relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) 1).obj
    (TopPair.ofSubset (X := TopCat.of I) marks)) →
    reducedSingularHomologyℤ 1 (TopCat.of (Quotient collapse))) : ¬ Surjective f := by
  have := relative_not_quotient.1
  have := relative_not_quotient.2.1
  exact not_surjective_countable_uncountable f

end ReciprocalCollapseTest
