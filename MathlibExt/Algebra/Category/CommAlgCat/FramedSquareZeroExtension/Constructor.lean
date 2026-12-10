/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Basic
public import Mathlib.RingTheory.Extension.Basic
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Constructing framed square-zero extensions from their projections

The cotangent space of a surjective projection is its kernel modulo
the square of the kernel, with the canonical action of the base algebra.
For a square-zero kernel the quotient map is bijective. Transporting this
action back to the actual kernel defines its module structure and proves
that scalar multiplication is multiplication by any lift.

A framing may be supplied on the cotangent space, or as an additive
kernel equivalence compatible with actual lift multiplication. Neither
constructor requires an algebra structure of the base on the extending
algebra or a separately supplied module structure on its kernel.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k]
variable {E S : CommAlgCat.{u} k}

/-- The literal kernel ideal of the specified projection. -/
abbrev projectionKernel (proj : E ⟶ S) : Ideal ↥E :=
  RingHom.ker proj.hom.toRingHom

/-- The extension data associated to a surjective algebra projection. -/
abbrev projectionExtension (proj : E ⟶ S) (hproj : Function.Surjective proj.hom) :
    Algebra.Extension.{u} k ↥S :=
  Algebra.Extension.ofSurjective proj.hom hproj

/-- The cotangent quotient, with its canonical base-algebra action. -/
abbrev kernelCotangent (proj : E ⟶ S) (hproj : Function.Surjective proj.hom) : Type u :=
  (projectionExtension proj hproj).Cotangent

/-- Square-zero multiplication makes the quotient map injective. -/
theorem kernelCotangent_mk_injective
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥) :
    Function.Injective
      (Algebra.Extension.Cotangent.mk (P := projectionExtension proj hproj)) := by
  let P := projectionExtension proj hproj
  have hsqP : P.ker * P.ker = ⊥ := by
    change projectionKernel proj * projectionKernel proj = ⊥
    exact hsq
  have hpow : P.ker ^ 2 = ⊥ := by
    rw [Submodule.pow_succ, Submodule.pow_one, hsqP]
  intro x y hxy
  have hmem : (x : P.Ring) - (y : P.Ring) ∈ P.ker ^ 2 :=
    (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem (P := P) x y).1 hxy
  have hzero : (x : P.Ring) - (y : P.Ring) = 0 :=
    Ideal.mem_bot.mp (hpow ▸ hmem)
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- The quotient map identifies the actual square-zero kernel with the cotangent space. -/
def kernelCotangentAddEquiv
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥) :
    ↥(projectionKernel proj) ≃+ kernelCotangent proj hproj :=
  AddEquiv.ofBijective
    (Algebra.Extension.Cotangent.mk (P := projectionExtension proj hproj))
    ⟨kernelCotangent_mk_injective proj hproj hsq,
      Algebra.Extension.Cotangent.mk_surjective (P := projectionExtension proj hproj)⟩

@[simp]
theorem kernelCotangentAddEquiv_apply
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥)
    (x : ↥(projectionKernel proj)) :
    kernelCotangentAddEquiv proj hproj hsq x =
      Algebra.Extension.Cotangent.mk (P := projectionExtension proj hproj) x := rfl

/-- The canonical base action on the kernel is transported from the cotangent module. -/
@[instance_reducible]
def kernelModule (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥) :
    Module ↥S ↥(projectionKernel proj) :=
  (kernelCotangentAddEquiv proj hproj hsq).module ↥S

/-- The same native quotient map becomes linear for the canonical kernel action. -/
def kernelCotangentLinearEquiv
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥) :
    letI := kernelModule proj hproj hsq
    ↥(projectionKernel proj) ≃ₗ[↥S] kernelCotangent proj hproj :=
  (kernelCotangentAddEquiv proj hproj hsq).linearEquiv ↥S

/-- The canonical scalar action agrees with multiplication by every scalar lift. -/
theorem kernelModule_smul_eq_lift_mul
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥) :
    letI := kernelModule proj hproj hsq
    ∀ (s : ↥S) (x : ↥(projectionKernel proj)) (lift : ↥E),
      proj.hom lift = s → ((s • x : ↥(projectionKernel proj)) : ↥E) = lift * (x : ↥E) := by
  letI := kernelModule proj hproj hsq
  intro s x lift hlift
  have hx : (s • x : ↥(projectionKernel proj)) = lift • x := by
    apply (kernelCotangentLinearEquiv proj hproj hsq).injective
    calc
      kernelCotangentLinearEquiv proj hproj hsq (s • x) =
          s • kernelCotangentLinearEquiv proj hproj hsq x :=
        (kernelCotangentLinearEquiv proj hproj hsq).map_smul s x
      _ = proj.hom lift • kernelCotangentLinearEquiv proj hproj hsq x := by rw [hlift]
      _ = kernelCotangentLinearEquiv proj hproj hsq (lift • x) := by
        change proj.hom lift •
            Algebra.Extension.Cotangent.mk (P := projectionExtension proj hproj) x =
          Algebra.Extension.Cotangent.mk (P := projectionExtension proj hproj) (lift • x)
        exact ((Algebra.Extension.Cotangent.mk (P := projectionExtension proj hproj)).map_smul
          lift x).symm
  exact congrArg Subtype.val hx

/-- Multiplication compatibility makes an additive kernel framing linear. -/
def kernelLinearEquivOfLiftCompatible
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥)
    {M : ModuleCat.{u} ↥S}
    (α : ↥(projectionKernel proj) ≃+ M.carrier)
    (hα : ∀ (lift : ↥E) (x : ↥(projectionKernel proj)),
      α (lift • x) = proj.hom lift • α x) :
    letI := kernelModule proj hproj hsq
    ↥(projectionKernel proj) ≃ₗ[↥S] M.carrier := by
  letI := kernelModule proj hproj hsq
  refine
    { toFun := α
      invFun := α.symm
      left_inv := α.symm_apply_apply
      right_inv := α.apply_symm_apply
      map_add' := α.map_add
      map_smul' := ?_ }
  intro s x
  obtain ⟨lift, hlift⟩ := hproj s
  have hx : (s • x : ↥(projectionKernel proj)) = lift • x := by
    apply Subtype.ext
    exact kernelModule_smul_eq_lift_mul proj hproj hsq s x lift hlift
  rw [hx]
  simpa only [RingHom.id_apply, hlift] using hα lift x

/-- Construct a framed extension from a framing of its cotangent quotient. -/
def ofCotangentFraming
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥)
    {M : ModuleCat.{u} ↥S}
    (α : kernelCotangent proj hproj ≃ₗ[↥S] M.carrier) :
    CommAlgCat.FramedSquareZeroExtension S M := by
  letI := kernelModule proj hproj hsq
  exact
    { E := E
      proj := proj
      ker := projectionKernel proj
      proj_surj := hproj
      ker_eq := rfl
      sqZero := hsq
      kerMod := kernelModule proj hproj hsq
      smul_eq_lift_mul := kernelModule_smul_eq_lift_mul proj hproj hsq
      kerIso := (kernelCotangentLinearEquiv proj hproj hsq).trans α }

/-- Construct a framed extension from an additive framing and its multiplication law. -/
def ofAdditiveFraming
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥)
    {M : ModuleCat.{u} ↥S}
    (α : ↥(projectionKernel proj) ≃+ M.carrier)
    (hα : ∀ (lift : ↥E) (x : ↥(projectionKernel proj)),
      α (lift • x) = proj.hom lift • α x) :
    CommAlgCat.FramedSquareZeroExtension S M := by
  letI := kernelModule proj hproj hsq
  exact
    { E := E
      proj := proj
      ker := projectionKernel proj
      proj_surj := hproj
      ker_eq := rfl
      sqZero := hsq
      kerMod := kernelModule proj hproj hsq
      smul_eq_lift_mul := kernelModule_smul_eq_lift_mul proj hproj hsq
      kerIso := kernelLinearEquivOfLiftCompatible proj hproj hsq α hα }

/-- The additive constructor retains the specified framing on each literal kernel element. -/
@[simp]
theorem ofAdditiveFraming_kerIso_apply
    (proj : E ⟶ S) (hproj : Function.Surjective proj.hom)
    (hsq : projectionKernel proj * projectionKernel proj = ⊥)
    {M : ModuleCat.{u} ↥S}
    (α : ↥(projectionKernel proj) ≃+ M.carrier)
    (hα : ∀ (lift : ↥E) (x : ↥(projectionKernel proj)),
      α (lift • x) = proj.hom lift • α x)
    (x : ↥(projectionKernel proj)) :
    (ofAdditiveFraming proj hproj hsq α hα).kerIso x = α x := by
  unfold ofAdditiveFraming kernelLinearEquivOfLiftCompatible
  rfl

end CommAlgCat.FramedSquareZeroExtension
