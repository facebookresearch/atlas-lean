/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiScalarRange
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Native tensor comparisons on the countable product of scalar modules

The concrete product charts identify the native categorical comparison,
followed by the product of right unitors, with `piScalarRightHom`.
This is an equation between the original comparison maps, not a
product-preservation hypothesis.

For the polynomial module over a nontrivial commutative ring, the native
comparison is not epi. Consequently polynomial tensoring does not
preserve the countable product of copies of the scalar module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

namespace ModuleCat

section Comparison

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

local notation "U" => ModuleCat.of R R
local notation "H" => tensorLeft M
local notation "P" => ∏ᶜ fun _ : ℕ => U
local notation "Q" => ∏ᶜ fun _ : ℕ => H.obj U
local notation "PM" => ∏ᶜ fun _ : ℕ => M
local notation "eR" => ModuleCat.piIsoPi (fun _ : ℕ => U)
local notation "eM" => ModuleCat.piIsoPi (fun _ : ℕ => M)
local notation "c" => piComparison H (fun _ : ℕ => U)
local notation "πR" n => Pi.π (fun _ : ℕ => U) n
local notation "πQ" n => Pi.π (fun _ : ℕ => H.obj U) n
local notation "πM" n => Pi.π (fun _ : ℕ => M) n

/-- Native product charts and right unitors identify the actual scalar-product comparison. -/
theorem tensorUnitProductComparison_eq_piScalarRightHom :
    H.map eR.hom ≫ ModuleCat.ofHom (TensorProduct.piScalarRightHom R R M ℕ) =
      c ≫ Pi.map (fun _ : ℕ => (ρ_ M).hom) ≫ eM.hom := by
  have hR (p : P) (n : ℕ) : eR.hom p n = πR n p :=
    congrArg (fun f : P ⟶ U => f p)
      (ModuleCat.piIsoPi_hom_ker_subtype (fun _ : ℕ => U) n)
  have hM (p : PM) (n : ℕ) : eM.hom p n = πM n p :=
    congrArg (fun f : PM ⟶ M => f p)
      (ModuleCat.piIsoPi_hom_ker_subtype (fun _ : ℕ => M) n)
  have hP (p : Q) (n : ℕ) :
      πM n (Pi.map (fun _ : ℕ => (ρ_ M).hom) p) = (ρ_ M).hom (πQ n p) :=
    congrArg (fun f : Q ⟶ M => f p) (Pi.map_π (fun _ : ℕ => (ρ_ M).hom) n)
  have hC (m : M) (p : P) (n : ℕ) :
      πQ n (c (m ⊗ₜ[R] p)) = m ⊗ₜ[R] πR n p := by
    change (c ≫ πQ n) (m ⊗ₜ[R] p) = _
    rw [piComparison_comp_π]
    change (M ◁ πR n) (m ⊗ₜ[R] p) = _
    exact ModuleCat.MonoidalCategory.whiskerLeft_apply M (πR n) m p
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m p
  funext n
  change TensorProduct.piScalarRightHom R R M ℕ
      ((M ◁ eR.hom) (m ⊗ₜ[R] p)) n =
    eM.hom (Pi.map (fun _ : ℕ => (ρ_ M).hom) (c (m ⊗ₜ[R] p))) n
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, TensorProduct.piScalarRightHom_tmul, hR,
    hM, hP, hC, ModuleCat.MonoidalCategory.rightUnitor_hom_apply]

end Comparison

section Polynomial

variable (R : Type u) [CommRing R] [Nontrivial R]

/-- The native polynomial-tensor comparison is not epi on the countable scalar product. -/
theorem polynomial_tensor_piComparison_not_epi :
    ¬ Epi (piComparison (tensorLeft (ModuleCat.of R (Polynomial R)))
      (fun _ : ℕ => ModuleCat.of R R)) := by
  intro h
  let G : ModuleCat.{u} R := ModuleCat.of R (Polynomial R)
  let U : ModuleCat.{u} R := ModuleCat.of R R
  let H := tensorLeft G
  let c := piComparison H (fun _ : ℕ => U)
  let q := ModuleCat.ofHom (TensorProduct.piScalarRightHom R R G ℕ)
  letI : Epi c := h
  haveI : IsIso (Pi.map (fun _ : ℕ => (ρ_ G).hom)) := by infer_instance
  haveI : Epi (H.map (ModuleCat.piIsoPi (fun _ : ℕ => U)).hom ≫ q) := by
    change Epi ((tensorLeft G).map (ModuleCat.piIsoPi (fun _ : ℕ => U)).hom ≫
      ModuleCat.ofHom (TensorProduct.piScalarRightHom R R G ℕ))
    rw [tensorUnitProductComparison_eq_piScalarRightHom]
    infer_instance
  haveI : Epi q := epi_of_epi
    (H.map (ModuleCat.piIsoPi (fun _ : ℕ => U)).hom) q
  exact TensorProduct.polynomial_piScalarRightHom_not_surjective R
    ((ModuleCat.epi_iff_surjective q).1 (inferInstance : Epi q))

/-- Polynomial tensoring does not preserve this original countable product of scalar modules. -/
theorem polynomial_tensor_not_preserves_unit_product :
    ¬ PreservesLimit (Discrete.functor (fun _ : ℕ => ModuleCat.of R R))
      (tensorLeft (ModuleCat.of R (Polynomial R))) := by
  intro h
  letI : PreservesLimit (Discrete.functor (fun _ : ℕ => ModuleCat.of R R))
      (tensorLeft (ModuleCat.of R (Polynomial R))) := h
  haveI : IsIso (piComparison (tensorLeft (ModuleCat.of R (Polynomial R)))
      (fun _ : ℕ => ModuleCat.of R R)) := by infer_instance
  exact polynomial_tensor_piComparison_not_epi R inferInstance

end Polynomial

end ModuleCat
