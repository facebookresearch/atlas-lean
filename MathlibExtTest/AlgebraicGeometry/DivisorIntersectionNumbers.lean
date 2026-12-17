/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers

/-! # Tests for the intersection numbers of divisors -/

open AlgebraicGeometry MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers

universe u

namespace MathlibExtTest.DivisorIntersectionNumbers

variable {V : Scheme.{u}}

-- The zero divisor has empty support.
example : divisorSupport (0 : AlgebraicCycle V ℤ) = ∅ := by
  simp [divisorSupport]

-- A tuple of divisors one of which is zero has empty common support.
example {n : ℕ} (D : Fin n → AlgebraicCycle V ℤ) (i : Fin n) (hi : D i = 0) :
    ⋂ j, divisorSupport (D j) = ∅ :=
  Set.eq_empty_of_subset_empty fun x hx ↦ by
    simpa [divisorSupport, hi] using Set.mem_iInter.mp hx i

-- With no divisors the common support is the whole scheme, so proper intersection at `P`
-- says that `P` is an isolated point of the scheme.
example (P : V) :
    IntersectProperlyAt (Fin.elim0 : Fin 0 → AlgebraicCycle V ℤ) P ↔ IsOpen {P} := by
  simp only [IntersectProperlyAt, Set.iInter_of_empty, Set.inter_univ]
  exact ⟨fun ⟨U, hU, h⟩ ↦ h ▸ hU, fun h ↦ ⟨{P}, h, rfl⟩⟩

section Integral

variable [IsIntegral V] [IsLocallyNoetherian V]

-- Linear equivalence is reflexive: the difference is the divisor of the function `1`.
example (D : AlgebraicCycle V ℤ) : IsLinearlyEquivalent D D :=
  ⟨1, one_ne_zero, fun x ↦ by simp⟩

-- A cycle linearly equivalent to a Weil divisor is a Weil divisor: the order of vanishing is
-- zero away from the points of coheight one.
example (D D' : AlgebraicCycle V ℤ) (hD : D.IsWeilDivisor) (h : IsLinearlyEquivalent D' D) :
    D'.IsWeilDivisor := by
  obtain ⟨f, -, hf⟩ := h
  intro x hx
  by_contra hcx
  have hDx : D x = 0 := by
    by_contra hne
    exact hcx (hD hne)
  have := hf x
  rw [Scheme.ord_eq_zero_of_coheight_neq_one hcx, hDx, sub_zero] at this
  exact hx this

-- The function `1` is a local equation of the zero divisor at every point.
example (P : V) : IsLocalEquation (0 : AlgebraicCycle V ℤ) P 1 :=
  ⟨one_ne_zero, fun x _ _ ↦ by simp⟩

variable (k : Type u) [Field k] [V.Over (Spec (.of k))]

-- With no divisors, the local intersection number at `P` is `dim_k 𝒪_P`.
example (P : V) :
    letI : Algebra k (V.presheaf.stalk P) :=
      (Scheme.stalkAlgebraMap (V.asOver (Spec (.of k))) P).toAlgebra
    localIntersectionNumber k (Fin.elim0 : Fin 0 → AlgebraicCycle V ℤ) P =
      Module.finrank k (V.presheaf.stalk P) := by
  let : Algebra k (V.presheaf.stalk P) :=
    (Scheme.stalkAlgebraMap (V.asOver (Spec (.of k))) P).toAlgebra
  have h : ∃ f : Fin 0 → V.presheaf.stalk P,
      ∀ i, IsLocalEquation ((Fin.elim0 : Fin 0 → AlgebraicCycle V ℤ) i) P (f i) :=
    ⟨Fin.elim0, fun i ↦ i.elim0⟩
  rw [localIntersectionNumber, dite_eq_left h, Set.range_eq_empty, Ideal.span_empty]
  exact (AlgEquiv.quotientBot k (V.presheaf.stalk P)).toLinearEquiv.finrank_eq

-- Divisors with empty common support have intersection number zero.
example {n : ℕ} (D : Fin n → AlgebraicCycle V ℤ) (h : ⋂ j, divisorSupport (D j) = ∅) :
    properIntersectionNumber k D = 0 := by
  simp [properIntersectionNumber, h]

-- The zero divisors in `n + 1` slots have intersection number zero: every term of the sum over
-- positive and negative parts has a zero divisor.
example (n : ℕ) :
    intersectionNumber k (fun _ : Fin (n + 1) ↦ (0 : AlgebraicCycle V ℤ)) = 0 := by
  have h (D : Fin (n + 1) → AlgebraicCycle V ℤ) (hD : D 0 = 0) :
      properIntersectionNumber k D = 0 := by
    have hempty : ⋂ j, divisorSupport (D j) = ∅ :=
      Set.eq_empty_of_subset_empty fun x hx ↦ by
        simpa [divisorSupport, hD] using Set.mem_iInter.mp hx 0
    simp [properIntersectionNumber, hempty]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [h _ (by cases s 0 <;> simp), Nat.cast_zero, mul_zero]

end Integral

end MathlibExtTest.DivisorIntersectionNumbers
