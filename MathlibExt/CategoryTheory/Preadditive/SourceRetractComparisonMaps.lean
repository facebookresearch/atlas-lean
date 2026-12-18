/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractCoefficientRestriction

/-!
# Coefficient maps between actual source retracts

Let \(u:X\to X'\) and \(v:Y\to Y'\) form a native retract of arrows.
Its endpoint retracts are the supplied \(X\triangleleft Y\) and \(X'\triangleleft Y'\).
Let \(\rho:A\to\operatorname{Cent}(p)\), \(\sigma:B\to\operatorname{Cent}(p')\),
and \(\chi:A\to B\) be actual ring maps.

The original square \(\rho(a)\gg v=v\gg\sigma(\chi(a))\), written diagrammatically,
earns the compressed square on \(u\). Precomposition by \(u,v\) is then linear
over \(A^{\mathrm{op}}\), after restricting the second coefficient action.
The actual source restrictions and extensions commute with these maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual larger coefficient square earns the compressed smaller square.**
For the supplied retract of arrows and ring maps \(\rho,\sigma,\chi\),
\(c(\rho(a))\gg u=u\gg c'(\sigma(\chi(a)))\) follows from the two original
inclusion/retraction squares and the given larger coefficient square.

Source: derived here.
-/
theorem sourceRetractComparison_compressed (a : A) :
    (retractCentralizerAction h.left (ρ a)).asHom ≫ u =
      u ≫ (retractCentralizerAction h.right (σ (χ a))).asHom := by
  change (h.i.left ≫ (ρ a).val.asHom ≫ h.r.left) ≫ u =
    u ≫ (h.i.right ≫ (σ (χ a)).val.asHom ≫ h.r.right)
  calc
    (h.i.left ≫ (ρ a).val.asHom ≫ h.r.left) ≫ u =
        h.i.left ≫ (ρ a).val.asHom ≫ (h.r.left ≫ u) := by
      simp only [Category.assoc]
    _ = h.i.left ≫ (ρ a).val.asHom ≫ (v ≫ h.r.right) := by rw [h.r_w]
    _ = h.i.left ≫ ((ρ a).val.asHom ≫ v) ≫ h.r.right := by
      simp only [Category.assoc]
    _ = h.i.left ≫ (v ≫ (σ (χ a)).val.asHom) ≫ h.r.right := by rw [hv a]
    _ = (h.i.left ≫ v) ≫ (σ (χ a)).val.asHom ≫ h.r.right := by
      simp only [Category.assoc]
    _ = (u ≫ h.i.right) ≫ (σ (χ a)).val.asHom ≫ h.r.right := by rw [h.i_w]
    _ = u ≫ (h.i.right ≫ (σ (χ a)).val.asHom ≫ h.r.right) := by
      simp only [Category.assoc]

variable (Z : C)

/-- **The actual larger source comparison is coefficient linear.**
For the original arrow \(v:Y\to Y'\), precomposition sends
\(f:Y'\to Z\) to \(f\circ v:Y\to Z\). Its linearity over \(A^{\mathrm{op}}\)
uses the actual larger coefficient square and scalar restriction along \(\chi\).

Source: derived here.
-/
def largerSourceComparison :
    letI := largerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    (Y' ⟶ Z) →ₗ[Aᵐᵒᵖ] (Y ⟶ Z) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  refine { toFun := fun f => v ≫ f, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    rw [Preadditive.comp_add]
  · intro a f
    change v ≫ ((σ (χ a.unop)).val.asHom ≫ f) =
      (ρ a.unop).val.asHom ≫ (v ≫ f)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g => g ≫ f) (hv a.unop).symm).trans (Category.assoc _ _ _))

/-- **The actual smaller source comparison is linear for the earned coefficients.**
For \(u:X\to X'\), precomposition is linear over \(A^{\mathrm{op}}\).
Its coefficient square is the proved compressed square, rather than an
extra linearity or expected-comparison premise.

Source: derived here.
-/
def smallerSourceComparison :
    letI := smallerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (X' ⟶ Z) →ₗ[Aᵐᵒᵖ] (X ⟶ Z) := by
  letI := smallerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  refine { toFun := fun f => u ≫ f, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    rw [Preadditive.comp_add]
  · intro a f
    change u ≫ ((retractCentralizerAction h.right (σ (χ a.unop))).asHom ≫ f) =
      (retractCentralizerAction h.left (ρ a.unop)).asHom ≫ (u ≫ f)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g => g ≫ f)
        (sourceRetractComparison_compressed h ρ σ χ hv a.unop).symm).trans
          (Category.assoc _ _ _))

/-- **The larger comparison retains its actual original arrow reader.**
For \(f:Y'\to Z\), the coefficient-linear comparison is \(f\circ v\).
The original scalar restrictions affect only its module structure.

Source: derived here.
-/
theorem largerSourceComparison_apply (f : Y' ⟶ Z) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    largerSourceComparison h ρ σ χ hv Z f = v ≫ f := rfl

/-- **The smaller comparison retains its original source arrow.**
For \(f:X'\to Z\), the earned coefficient-linear comparison is \(f\circ u\).

Source: derived here.
-/
theorem smallerSourceComparison_apply (f : X' ⟶ Z) :
    letI := smallerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    smallerSourceComparison h ρ σ χ hv Z f = u ≫ f := rfl

/-- **Original source restriction is natural in the supplied retract comparison.**
For the actual retract of arrows, \(R\,v^*=u^*R'\). The square is an
equality of coefficient-linear maps on the original hom groups.

Source: derived here.
-/
theorem restrictSourceCoefficients_comparison :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (restrictSourceCoefficients h.left Z ρ).comp (largerSourceComparison h ρ σ χ hv Z) =
      (smallerSourceComparison h ρ σ χ hv Z).comp
        (restrictSourceCoefficients h.right Z (σ.comp χ)) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  apply LinearMap.ext
  intro f
  change h.i.left ≫ (v ≫ f) = u ≫ (h.i.right ≫ f)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ f) h.i_w).trans (Category.assoc _ _ _))

/-- **Original source extension is natural in the supplied comparison.**
The same actual retract of arrows gives \(E\,u^*=v^*E'\), with the
original retraction maps and reindexed coefficients retained.

Source: derived here.
-/
theorem extendSourceCoefficients_comparison :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (extendSourceCoefficients h.left Z ρ).comp (smallerSourceComparison h ρ σ χ hv Z) =
      (largerSourceComparison h ρ σ χ hv Z).comp
        (extendSourceCoefficients h.right Z (σ.comp χ)) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  apply LinearMap.ext
  intro f
  change h.r.left ≫ (u ≫ f) = v ≫ (h.r.right ≫ f)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ f) h.r_w).trans (Category.assoc _ _ _))

end CategoryTheory.Limits.WeightedKernel
