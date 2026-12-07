/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Ideal.Quotient.PolynomialSystemSquareZeroLift

/-!
# Coefficient maps for square-zero polynomial lifting

A ring map carrying one ideal into another transports the evaluated Jacobian and
its ideal-valued defect for the coefficientwise image of the polynomial system.
It also acts on actual solution lifts by applying the ring map to each variable.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {A B σ τ : Type*} [CommRing A] [CommRing B]
  (g : A →+* B) {I : Ideal A} {J : Ideal B} (hg : I ≤ J.comap g)

private theorem aeval_map_coefficients (a : σ → A) (p : MvPolynomial σ A) :
    aeval (g ∘ a) (map g p) = g (aeval a p) := by
  simpa only [aeval_eq_eval, eval_map] using (eval₂_comp g a p).symm

/-- Restrict the coefficient map to the two ideals as a semilinear map. -/
def squareZeroCorrectionMap : I →ₛₗ[g] J :=
  (g.toSemilinearMap.comp I.subtype).codRestrict J fun x ↦ hg x.property

include hg in
/-- The coefficientwise image of a quotient solution again solves the mapped equations. -/
theorem squareZeroQuotientSolution_map (F : τ → MvPolynomial σ A) (a : σ → A)
    (ha : ∀ j, Ideal.Quotient.mk I (aeval a (F j)) = 0) (j : τ) :
    Ideal.Quotient.mk J (aeval (g ∘ a) (map g (F j))) = 0 := by
  rw [aeval_map_coefficients, ← Ideal.quotientMap_mk (H := hg), ha j, map_zero]

/-- The defect of the transported quotient solution is the image of the original defect. -/
theorem squareZeroDefect_map (F : τ → MvPolynomial σ A) (a : σ → A)
    (ha : ∀ j, Ideal.Quotient.mk I (aeval a (F j)) = 0) (j : τ) :
    squareZeroDefect J (fun j ↦ map g (F j)) (g ∘ a)
        (squareZeroQuotientSolution_map g hg F a ha) j =
      squareZeroCorrectionMap g hg (squareZeroDefect I F a ha j) := by
  apply Subtype.ext
  exact aeval_map_coefficients g a (F j)

/-- The Jacobian of the mapped system intertwines the semilinear maps on correction tuples. -/
theorem squareZeroJacobian_map [Fintype σ] (F : τ → MvPolynomial σ A) (a : σ → A)
    (d : σ → I) (j : τ) :
    squareZeroJacobian J (fun j ↦ map g (F j)) (g ∘ a) (squareZeroCorrectionMap g hg ∘ d) j =
      squareZeroCorrectionMap g hg (squareZeroJacobian I F a d j) := by
  apply Subtype.ext
  change (squareZeroJacobian J _ (g ∘ a) (squareZeroCorrectionMap g hg ∘ d) j : B) =
    g (squareZeroJacobian I F a d j : A)
  rw [squareZeroJacobian_apply, squareZeroJacobian_apply, Submodule.coe_sum, Submodule.coe_sum,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change aeval (g ∘ a) (pderiv i (map g (F j))) * g (d i : A) =
    g (aeval a (pderiv i (F j)) * (d i : A))
  rw [map_mul, pderiv_map, aeval_map_coefficients]

/-- Evaluating at the transported corrected tuple is the coefficient image of the original
value plus its evaluated Jacobian correction. -/
theorem aeval_map_corrected [Fintype σ] (hI : I ^ 2 = ⊥)
    (F : τ → MvPolynomial σ A) (a : σ → A) (d : σ → I) (j : τ) :
    aeval (fun i ↦ g (a i) + (squareZeroCorrectionMap g hg (d i) : B)) (map g (F j)) =
      g (aeval a (F j) + (squareZeroJacobian I F a d j : A)) := by
  have htuple : (fun i ↦ g (a i) + (squareZeroCorrectionMap g hg (d i) : B)) =
      g ∘ (fun i ↦ a i + (d i : A)) := funext fun i ↦ (g.map_add _ _).symm
  rw [htuple, aeval_map_coefficients, aeval_add_eq_add_squareZeroJacobian I hI]

/-- Apply a coefficient map to an actual solution lift. The resulting tuple solves the
mapped system and represents the transported quotient tuple. -/
def polynomialSolutionLiftMap (F : τ → MvPolynomial σ A) (a : σ → A) :
    {b : σ → A // (∀ i, Ideal.Quotient.mk I (b i) = Ideal.Quotient.mk I (a i)) ∧
      ∀ j, aeval b (F j) = 0} →
    {b : σ → B // (∀ i, Ideal.Quotient.mk J (b i) = Ideal.Quotient.mk J (g (a i))) ∧
      ∀ j, aeval b (map g (F j)) = 0} :=
  fun b ↦ ⟨g ∘ b.val, fun i ↦ by
    change Ideal.Quotient.mk J (g (b.val i)) = Ideal.Quotient.mk J (g (a i))
    rw [← Ideal.quotientMap_mk (H := hg), ← Ideal.quotientMap_mk (H := hg), b.property.1 i],
    fun j ↦ by rw [aeval_map_coefficients, b.property.2 j, map_zero]⟩

end MvPolynomial
