/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Holomorphic.Polydisc
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Holomorphic function algebras on complex polydisc bodies

Complex-valued intrinsic `MDifferentiable` functions form a subalgebra of all functions on a
polydisc body. Evaluation and precomposition are algebra maps. An ambient extension by zero
is differentiable on the open body, with no assertion outside it. The dimension-zero algebra
is identified with `ℂ` by evaluation, and precomposition gives a contravariant algebra functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace SyntheticDifferentialGeometry.Holomorphic

open Polydisc

/-- The subalgebra of functions on `P` satisfying complex `MDifferentiable` regularity, with
pointwise zero, one, addition, multiplication, and scalar constants. -/
def functionSubalgebra (P : HolomorphicPolydisc) : Subalgebra ℂ (P.toOpen → ℂ) where
  carrier := {f | MDifferentiable (modelWithCornersSelf ℂ P.Ambient)
    (modelWithCornersSelf ℂ ℂ) f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  algebraMap_mem' _ := mdifferentiable_const

/-- The type of complex-valued holomorphic functions on the open body of `P`. -/
abbrev HolomorphicFunction (P : HolomorphicPolydisc) := functionSubalgebra P

namespace HolomorphicFunction

/-- Holomorphic functions agree if their values agree at all points of the polydisc body. -/
@[ext]
lemma ext {P : HolomorphicPolydisc} {f g : HolomorphicFunction P}
    (h : ∀ x, (f : P.toOpen → ℂ) x = (g : P.toOpen → ℂ) x) : f = g :=
  Subtype.ext (funext h)

/-- Evaluation at `x : P.toOpen`, as the restriction of the evaluation algebra map
on all point functions to the holomorphic subalgebra. -/
def eval (P : HolomorphicPolydisc) (x : P.toOpen) : HolomorphicFunction P →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : P.toOpen ↦ ℂ) x).comp (functionSubalgebra P).val

/-- Evaluation of a holomorphic function returns its value at the chosen body point. -/
@[simp]
lemma eval_apply (P : HolomorphicPolydisc) (x : P.toOpen) (f : HolomorphicFunction P) :
    eval P x f = (f : P.toOpen → ℂ) x := rfl

/-- Extend `f` to the ambient coordinate space using `Function.extend`, with default value
zero off the image of the body inclusion. -/
def ambientExtension (P : HolomorphicPolydisc) (f : HolomorphicFunction P) : P.Ambient → ℂ :=
  Function.extend (Subtype.val : P.toOpen → P.Ambient) (f : P.toOpen → ℂ) 0

/-- The extension by zero retains the prescribed value at every point of the body. -/
@[simp]
lemma ambientExtension_apply (P : HolomorphicPolydisc) (f : HolomorphicFunction P) (x : P.toOpen) :
    ambientExtension P f x.1 = (f : P.toOpen → ℂ) x :=
  Subtype.val_injective.extend_apply (f : P.toOpen → ℂ) 0 x

/-- The ambient extension of an intrinsic holomorphic function is complex differentiable
on `P.carrier`; no differentiability at its boundary or outside it is claimed. -/
lemma differentiableOn_ambientExtension (P : HolomorphicPolydisc) (f : HolomorphicFunction P) :
    DifferentiableOn ℂ (ambientExtension P f) P.carrier := by
  intro z hz
  let x : P.toOpen := ⟨z, hz⟩
  have hsub : MDifferentiableAt (modelWithCornersSelf ℂ P.Ambient)
      (modelWithCornersSelf ℂ ℂ) (fun y : P.toOpen ↦ ambientExtension P f y.1) x := by
    have heq : (fun y : P.toOpen ↦ ambientExtension P f y.1) = (f : P.toOpen → ℂ) := by
      funext y
      exact ambientExtension_apply P f y
    rw [heq]
    exact f.2 x
  have hamb := (mdifferentiableAt_subtype_iff P.toOpen (ambientExtension P f) x).mp hsub
  exact hamb.differentiableAt.differentiableWithinAt

/-- Evaluation at the sole point identifies the zero-dimensional holomorphic function
algebra with `ℂ`; the inverse sends a scalar to the corresponding constant function. -/
def zeroAlgEquiv : HolomorphicFunction (zero ℂ) ≃ₐ[ℂ] ℂ :=
  AlgEquiv.ofAlgHom (eval (zero ℂ) (zero ℂ).centerPoint)
    (Algebra.ofId ℂ (HolomorphicFunction (zero ℂ)))
    (by
      apply AlgHom.ext
      intro c
      rfl)
    (by
      apply AlgHom.ext
      intro f
      apply ext
      intro x
      exact congrArg (f : (zero ℂ).toOpen → ℂ) (Subsingleton.elim _ _))

/-- The forward zero-dimensional comparison is evaluation at the unique body point. -/
@[simp]
lemma zeroAlgEquiv_apply (f : HolomorphicFunction (zero ℂ)) :
    zeroAlgEquiv f = (f : (zero ℂ).toOpen → ℂ) (zero ℂ).centerPoint := rfl

/-- The inverse zero-dimensional comparison sends `c` to the constant function of value `c`. -/
@[simp]
lemma zeroAlgEquiv_symm_apply (c : ℂ) (x : (zero ℂ).toOpen) :
    (zeroAlgEquiv.symm c : (zero ℂ).toOpen → ℂ) x = c := rfl

/-- Any two complex-algebra maps from the holomorphic functions on the zero-dimensional polydisc
to a complex algebra `A` agree; `A` is only assumed to be a semiring with `[Algebra ℂ A]`. -/
lemma zero_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    (f g : HolomorphicFunction (zero ℂ) →ₐ[ℂ] A) : f = g := by
  have hcomp : f.comp zeroAlgEquiv.symm.toAlgHom = g.comp zeroAlgEquiv.symm.toAlgHom :=
    Subsingleton.elim _ _
  apply AlgHom.ext
  intro h
  have hAt := congrArg (fun φ : ℂ →ₐ[ℂ] A ↦ φ (zeroAlgEquiv h)) hcomp
  have hround : zeroAlgEquiv.symm (zeroAlgEquiv h) = h := zeroAlgEquiv.symm_apply_apply h
  change f (zeroAlgEquiv.symm (zeroAlgEquiv h)) = g (zeroAlgEquiv.symm (zeroAlgEquiv h)) at hAt
  rwa [hround] at hAt

/-- Pullback along a holomorphic body map `g : P → Q` is the algebra map `f ↦ f ∘ g`. -/
def pullback {P Q : HolomorphicPolydisc} (g : P ⟶ Q) :
    HolomorphicFunction Q →ₐ[ℂ] HolomorphicFunction P where
  toFun f := ⟨(f : Q.toOpen → ℂ) ∘ g, f.2.comp (isMap_hom g)⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' _ := Subtype.ext rfl

/-- Pullback evaluates a function at the image of the chosen source point. -/
@[simp]
lemma pullback_apply {P Q : HolomorphicPolydisc} (g : P ⟶ Q) (f : HolomorphicFunction Q)
    (x : P.toOpen) : (pullback g f : P.toOpen → ℂ) x = (f : Q.toOpen → ℂ) (g x) := rfl

/-- Pullback along the identity polydisc map is the identity algebra map. -/
@[simp]
lemma pullback_id (P : HolomorphicPolydisc) :
    pullback (𝟙 P) = AlgHom.id ℂ (HolomorphicFunction P) := by
  apply AlgHom.ext
  intro f
  exact ext fun _ ↦ rfl

/-- Pullback reverses composition: `(f ≫ g)^* = f^* ∘ g^*` as algebra maps. -/
@[simp]
lemma pullback_comp {P Q R : HolomorphicPolydisc} (f : P ⟶ Q) (g : Q ⟶ R) :
    pullback (f ≫ g) = (pullback f).comp (pullback g) := by
  apply AlgHom.ext
  intro h
  exact ext fun _ ↦ rfl

/-- The contravariant body coordinate-algebra functor sends `P` to its holomorphic function
algebra and a reversed body arrow `g` to precomposition by `g.unop`. -/
def functor : (HolomorphicPolydisc)ᵒᵖ ⥤ CommAlgCat ℂ where
  obj P := CommAlgCat.of ℂ (HolomorphicFunction P.unop)
  map f := CommAlgCat.ofHom (pullback f.unop)
  map_id P := by
    apply CommAlgCat.hom_ext
    exact pullback_id P.unop
  map_comp f g := by
    apply CommAlgCat.hom_ext
    exact pullback_comp g.unop f.unop

/-- The type-valued presheaf obtained by forgetting the holomorphic coordinate algebra. -/
def presheaf : (HolomorphicPolydisc)ᵒᵖ ⥤ Type := functor ⋙ forget (CommAlgCat ℂ)

/-- Holomorphic functions as function-valued presheaf data: evaluation is the underlying
function, regularity is intrinsic complex `MDifferentiable`, realization forms the subalgebra
element, and regularity is local along centered polydisc inclusions. -/
def descentData : (localMapStructure complexMapClass).FunctionData presheaf ℂ where
  eval P f x := ((show HolomorphicFunction P from f) : P.toOpen → ℂ) x
  eval_injective _ := fun f g h ↦ ext (congrFun h)
  eval_map _ _ _ := rfl
  IsRegular P f := MDifferentiable (M := P.toOpen) (modelWithCornersSelf ℂ P.Ambient)
    (modelWithCornersSelf ℂ ℂ) f
  eval_regular P f := (show HolomorphicFunction P from f).2
  ofRegular P f hf := show HolomorphicFunction P from ⟨f, hf⟩
  eval_ofRegular _ _ _ _ := rfl
  local_regular P f hlocal := by
    apply mdifferentiable_of_centered_local P f
    intro x
    obtain ⟨U, k, ⟨⟨Q, c, r, hr, hsub⟩⟩, hx, hreg⟩ := hlocal x
    exact ⟨c, r, hr, hsub, hx, hreg⟩

/-- Holomorphic scalar functions have unique amalgamations on every jointly-surjective
regular open cover of a complex polydisc body. -/
lemma isSheafFor_of_isOpenCovering {P : HolomorphicPolydisc} {R : Presieve P}
    (hR : (localMapStructure complexMapClass).IsOpenCovering R) : R.IsSheafFor presheaf :=
  (localMapStructure complexMapClass).isSheafFor descentData hR

/-- The holomorphic scalar-function presheaf is a sheaf for the topology generated by
jointly-surjective regular open embeddings with holomorphic inverses. -/
lemma isSheaf : Presieve.IsSheaf (bodyTopology complexMapClass) presheaf := by
  rw [bodyTopology, LocalMapStructure.openTopology, Presieve.isSheaf_coverage]
  intro P R hR
  exact isSheafFor_of_isOpenCovering hR

end HolomorphicFunction
end SyntheticDifferentialGeometry.Holomorphic
