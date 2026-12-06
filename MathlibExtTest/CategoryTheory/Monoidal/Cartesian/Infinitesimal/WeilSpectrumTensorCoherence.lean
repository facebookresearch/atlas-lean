/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTensorCoherence
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Consumers of relative tensor-spectrum associativity and symmetry

The stage square works with independent carrier universes. An iterated dual-number
example over `ZMod 2` checks the order of three distinct infinitesimal images, including
an iterated pure tensor with nonzero value.
-/

@[expose] public section

noncomputable section

namespace WeilSpectrumTensorCoherenceTest

open CategoryTheory MonoidalCategory Opposite WeilSpectrum
open scoped AddMonObj MonObj RingObj CommRingObj TensorProduct

universe u v uₖ a b c

section Stage

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))
  {A : Type a} [CommRing A] [Algebra k A] {B : Type b} [CommRing B] [Algebra k B]
  {E : Type c} [CommRing E] [Algebra k E] {S T : C}

/-- The left splitting route at the restricted stage is the restriction of the right route. -/
example (q : S ⟶ T) (p : PointHom scalars (A ⊗[k] (B ⊗[k] E)) T) :
    (tensorTripleLeftIso scalars A B E).hom.app (op S)
        ((tensorAssocPresheafIso scalars A B E).hom.app (op S)
          ((presheaf scalars (A ⊗[k] (B ⊗[k] E))).map q.op p)) =
      (pointTriplePresheaf scalars A B E).map q.op
        ((tensorTripleRightIso scalars A B E).hom.app (op T) p) := by
  let route := tensorAssocPresheafIso scalars A B E ≪≫ tensorTripleLeftIso scalars A B E
  change route.hom.app (op S) _ = _
  have h : route = tensorTripleRightIso scalars A B E := tensorPresheafIso_assoc scalars A B E
  rw [h]
  rfl

end Stage

section Triple

private abbrev k₂ := ZMod 2
private abbrev E := DualNumber k₂
private abbrev E₂ := DualNumber E
private abbrev stage := Bool

private local instance : CommRing (E ⊗[k₂] E) :=
  Algebra.TensorProduct.instCommRing (R := k₂) (A := E) (B := E)

private local instance : Algebra k₂ (E ⊗[k₂] E) :=
  Algebra.TensorProduct.instAlgebra (R := k₂) (A := E) (B := E)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev inner : E₂ := TrivSqZeroExt.inl (DualNumber.eps : E)
private abbrev outer : E₂ := DualNumber.eps
private abbrev mixed : E₂ := TrivSqZeroExt.inr (DualNumber.eps : E)

private theorem inner_sq : inner * inner = 0 := by
  change (TrivSqZeroExt.inlAlgHom k₂ E E) DualNumber.eps *
    (TrivSqZeroExt.inlAlgHom k₂ E E) DualNumber.eps = 0
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

private theorem mixed_sq : mixed * mixed = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem mixed_ne_zero : inner * outer ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : k₂) ≠ 0) (congrArg (fun z : E₂ ↦ z.snd.snd) h)

private def constant (x : E₂) : stage ⟶ E₂ := ↾fun _ ↦ x

private def scalars₂ : k₂ →+* (𝟙_ (Type 0) ⟶ E₂) where
  toFun a := ↾fun _ ↦ algebraMap k₂ E₂ a
  map_one' := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_one (algebraMap k₂ E₂))
  map_zero' := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_zero (algebraMap k₂ E₂))
  map_add' a b := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_add (algebraMap k₂ E₂) a b)
  map_mul' a b := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_mul (algebraMap k₂ E₂) a b)

private def point (x : E₂) (hx : x * x = 0) : PointHom scalars₂ E stage :=
  letI := PolynomialLocus.scalarAlgebra E₂ scalars₂ stage
  DualNumber.lift (R := k₂) (A := k₂) (B := stage ⟶ E₂)
    ⟨(Algebra.ofId k₂ (stage ⟶ E₂), constant x),
      ConcreteCategory.hom_ext _ _ (fun _ ↦ hx), fun a ↦ (Algebra.commutes a (constant x)).symm⟩

private theorem point_eps (x : E₂) (hx : x * x = 0) :
    point x hx DualNumber.eps = constant x := by
  let := PolynomialLocus.scalarAlgebra E₂ scalars₂ stage
  exact DualNumber.lift_apply_eps (R := k₂) (A := k₂) (B := stage ⟶ E₂) _

private abbrev point₁ := point inner inner_sq
private abbrev point₂ := point outer DualNumber.eps_mul_eps
private abbrev point₃ := point mixed mixed_sq

/-- Three distinct points; even swapping the first and last cannot pass the ordered readback. -/
example : point₁ ≠ point₂ ∧ point₂ ≠ point₃ ∧ point₁ ≠ point₃ := by
  have x12 : inner ≠ outer := fun h ↦ (one_ne_zero : (1 : k₂) ≠ 0)
    (congrArg (fun z : E₂ ↦ z.fst.snd) h)
  have x23 : outer ≠ mixed := fun h ↦ (one_ne_zero : (1 : k₂) ≠ 0)
    (congrArg (fun z : E₂ ↦ z.snd.fst) h)
  have x13 : inner ≠ mixed := fun h ↦ (one_ne_zero : (1 : k₂) ≠ 0)
    (congrArg (fun z : E₂ ↦ z.fst.snd) h)
  have read {x y : E₂} {hx : x * x = 0} {hy : y * y = 0}
      (h : point x hx = point y hy) : x = y := by
    have h' := congrArg (fun f : PointHom scalars₂ E stage ↦ f DualNumber.eps true) h
    rw [point_eps, point_eps] at h'
    exact h'
  exact ⟨fun h ↦ x12 (read h), fun h ↦ x23 (read h), fun h ↦ x13 (read h)⟩

private abbrev triple := (point₁, point₂, point₃)
private abbrev split := tensorTripleRightIso scalars₂ E E E
private abbrev associate := tensorAssocPresheafIso scalars₂ E E E
private abbrev splitLeft := tensorTripleLeftIso scalars₂ E E E

private def rightPoint : PointHom scalars₂ (E ⊗[k₂] (E ⊗[k₂] E)) stage :=
  (tensorPointEquiv scalars₂ E (E ⊗[k₂] E) stage).symm
    (point₁, (tensorPointEquiv scalars₂ E E stage).symm (point₂, point₃))

private theorem right_readback : split.hom.app (op stage) rightPoint = triple := by
  let u := tensorPointEquiv scalars₂ E (E ⊗[k₂] E) stage
  let v := tensorPointEquiv scalars₂ E E stage
  change ((u rightPoint).1, v (u rightPoint).2) = triple
  have h : u rightPoint = (point₁, v.symm (point₂, point₃)) := u.apply_symm_apply _
  rw [h, v.apply_symm_apply]

/-- The native associator followed by left splitting reads back the same ordered triple. -/
example : splitLeft.hom.app (op stage) (associate.hom.app (op stage) rightPoint) = triple := by
  have h := congrArg (fun e : presheaf scalars₂ (E ⊗[k₂] (E ⊗[k₂] E)) ≅
      pointTriplePresheaf scalars₂ E E E ↦ e.hom.app (op stage) rightPoint)
    (tensorPresheafIso_assoc scalars₂ E E E)
  exact h.trans right_readback

/-- The inverse of the left route with the inverse associator recovers the entire input map. -/
example : associate.inv.app (op stage) (splitLeft.inv.app (op stage) triple) = rightPoint := by
  have h := congrArg (fun e : presheaf scalars₂ (E ⊗[k₂] (E ⊗[k₂] E)) ≅
      pointTriplePresheaf scalars₂ E E E ↦ e.inv.app (op stage) triple)
    (tensorPresheafIso_assoc scalars₂ E E E)
  refine h.trans ?_
  rw [← right_readback]
  exact (split.app (op stage)).toEquiv.symm_apply_apply rightPoint

/-- The iterated mixed tensor tests multiplication, not just the two individual inclusions. -/
example : rightPoint (DualNumber.eps ⊗ₜ[k₂] (DualNumber.eps ⊗ₜ[k₂] (1 : E)))
    true ≠ 0 := by
  unfold rightPoint
  rw [tensorPointEquiv_symm_tmul, tensorPointEquiv_symm_tmul, map_one]
  change (point₁ DualNumber.eps * (point₂ DualNumber.eps * (1 : stage ⟶ E₂))) true ≠ 0
  rw [point_eps, point_eps]
  change inner * (outer * 1) ≠ 0
  rw [mul_one]
  exact mixed_ne_zero

/-- The native commutor exchanges two genuinely different points. -/
example :
    (tensorPresheafIso scalars₂ E E).hom.app (op stage)
      ((tensorCommPresheafIso scalars₂ E E).hom.app (op stage)
        ((tensorPointEquiv scalars₂ E E stage).symm (point₁, point₃))) = (point₃, point₁) := by
  let p := (tensorPointEquiv scalars₂ E E stage).symm (point₁, point₃)
  have h := congrArg (fun e : presheaf scalars₂ (E ⊗[k₂] E) ≅
      pointPairPresheaf scalars₂ E E ↦ e.hom.app (op stage) p)
    (tensorPresheafIso_comm scalars₂ E E)
  refine h.trans ?_
  change ((tensorPointEquiv scalars₂ E E stage) p).swap = (point₃, point₁)
  exact congrArg _root_.Prod.swap ((tensorPointEquiv scalars₂ E E stage).apply_symm_apply _)

end Triple

end WeilSpectrumTensorCoherenceTest
