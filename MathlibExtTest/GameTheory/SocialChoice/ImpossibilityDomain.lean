/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ImpossibilityDomain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Tests for the characterization of impossibility domains

Three of Dokow and Holzman's examples (Section 2, pp. 499–502):

* Example 1, the doctrinal paradox $X = \{000, 010, 100, 111\}$ (the third issue is the conjunction
  of the first two): no arc of $G_X$ goes from a position $0$ to a position $1$. By the theorem, $X$
  is not an impossibility domain, as it is not totally blocked.
* Example 3, $X = \{001, 010, 100, 111\}$ (an odd number of ones): $X$ is closed under sums of three
  elements. By the theorem, $X$ is not an impossibility domain, as it is an affine subspace.
* Example 4, $X = \{0000, 0101, 1001, 1111\}$ (conjunction and disjunction of the first two
  issues): $G_X$ has the cycle $0_1 \to 0_4 \to 0_3 \to 0_2 \to 1_1 \to 1_3 \to 1_4 \to 1_2 \to 0_1$
  through all eight vertices, and $0000 + 0101 + 1001 = 1100 \notin X$. By the theorem, $X$ is an
  impossibility domain, as it is totally blocked and not an affine subspace.
-/

namespace MathlibExt.GameTheory.SocialChoice.BinaryAggregation

/-! ### Example 1: the doctrinal paradox -/

private def doctrinal : Set (Fin 3 → Fin 2) :=
  {x | x ∈ ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 1]} : Finset (Fin 3 → Fin 2))}

private instance : DecidablePred (· ∈ doctrinal) := fun x => by
  unfold doctrinal
  infer_instance

/-- The doctrinal paradox is not an impossibility domain. -/
example : ¬IsImpossibilityDomain doctrinal := by
  have hX : IsNonDegenerate doctrinal := by decide
  have harc : ∀ k ℓ : Fin 3, ¬(mipeGraph doctrinal).Adj (0, k) (1, ℓ) := by decide
  -- The vertices reachable from `0₁` hold position `0`.
  have hreach : ∀ b, Relation.ReflTransGen (mipeGraph doctrinal).Adj (0, 0) b → b.1 = 0 := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hbc ih =>
      rename_i b c _
      obtain ⟨b₁, b₂⟩ := b
      obtain ⟨c₁, c₂⟩ := c
      change b₁ = 0 at ih
      subst ih
      change c₁ = 0
      by_contra hc
      have : c₁ = 1 := by
        fin_cases c₁
        · exact absurd rfl hc
        · rfl
      subst this
      exact harc b₂ c₂ hbc
  rw [isImpossibilityDomain_iff hX]
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd (hreach (1, 0) (h _ _)) (by decide)

/-! ### Example 3: an affine subspace -/

private def oddOnes : Set (Fin 3 → Fin 2) :=
  {x | x ∈ ({![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 1, 1]} : Finset (Fin 3 → Fin 2))}

private instance : DecidablePred (· ∈ oddOnes) := fun x => by
  unfold oddOnes
  infer_instance

/-- The evaluations with an odd number of ones form a possibility domain. -/
example : ¬IsImpossibilityDomain oddOnes := by
  have hX : IsNonDegenerate oddOnes := by decide
  have hclosed : ∀ x ∈ oddOnes, ∀ y ∈ oddOnes, ∀ z ∈ oddOnes, x + y + z ∈ oddOnes := by decide
  rw [isImpossibilityDomain_iff hX]
  rintro ⟨-, h⟩
  exact h ((exists_eq_image_add_iff oddOnes).2 ⟨⟨![0, 0, 1], by decide⟩, hclosed⟩)

/-! ### Example 4: conjunction and disjunction -/

private def andOr : Set (Fin 4 → Fin 2) :=
  {x | x ∈ ({![0, 0, 0, 0], ![0, 1, 0, 1], ![1, 0, 0, 1], ![1, 1, 1, 1]} :
    Finset (Fin 4 → Fin 2))}

private instance : DecidablePred (· ∈ andOr) := fun x => by
  unfold andOr
  infer_instance

-- A cycle of `G_X` through all eight vertices.
private def cycle : Fin 8 → Fin 2 × Fin 4 :=
  ![(0, 0), (0, 3), (0, 2), (0, 1), (1, 0), (1, 2), (1, 3), (1, 1)]

private theorem cycle_adj :
    ∀ i : Fin 7, (mipeGraph andOr).Adj (cycle i.castSucc) (cycle i.succ) := by
  decide

private theorem cycle_adj_last : (mipeGraph andOr).Adj (cycle (Fin.last 7)) (cycle 0) := by
  decide

private theorem exists_cycle_eq : ∀ a : Fin 2 × Fin 4, ∃ i, cycle i = a := by
  decide

private theorem isTotallyBlocked_andOr : IsTotallyBlocked andOr := by
  -- Every vertex of the cycle is reached from its first vertex, and reaches it.
  have hfrom : ∀ i : Fin 8, Relation.ReflTransGen (mipeGraph andOr).Adj (cycle 0) (cycle i) :=
    Fin.induction Relation.ReflTransGen.refl fun i h => h.tail (cycle_adj i)
  have hto : ∀ i : Fin 8, Relation.ReflTransGen (mipeGraph andOr).Adj (cycle i) (cycle 0) :=
    Fin.reverseInduction (Relation.ReflTransGen.single cycle_adj_last)
      fun i h => Relation.ReflTransGen.head (cycle_adj i) h
  refine ⟨by decide, fun a b => ?_⟩
  obtain ⟨i, rfl⟩ := exists_cycle_eq a
  obtain ⟨j, rfl⟩ := exists_cycle_eq b
  exact (hto i).trans (hfrom j)

/-- Conjunction and disjunction of two issues form an impossibility domain. -/
example : IsImpossibilityDomain andOr := by
  have hX : IsNonDegenerate andOr := by decide
  refine (isImpossibilityDomain_iff hX).2 ⟨isTotallyBlocked_andOr, fun h => ?_⟩
  obtain ⟨-, hclosed⟩ := (exists_eq_image_add_iff andOr).1 h
  exact absurd (hclosed ![0, 0, 0, 0] (by decide) ![0, 1, 0, 1] (by decide) ![1, 0, 0, 1]
    (by decide)) (by decide)

end MathlibExt.GameTheory.SocialChoice.BinaryAggregation
