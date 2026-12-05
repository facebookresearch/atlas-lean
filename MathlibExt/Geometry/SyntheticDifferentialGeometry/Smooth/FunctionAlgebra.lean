/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianSpace
public import MathlibExt.Geometry.Manifold.Algebra.Precomposition
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Real characters of Cartesian smooth functions

A real-algebra character `χ` of the algebra of smooth real functions on a
finite real Cartesian space is evaluation at the point `x` with `x i = χ (x ↦ x i)`.
If `χ g ≠ g x`, the sum of squares of `g - χ g` and the coordinate differences is
a nowhere-vanishing smooth function sent to `0`, contradicting invertibility. No
continuity of `χ` is assumed, and the argument uses the order of the reals.

Consequently real-algebra maps between these function algebras are exactly
precomposition by smooth maps: the contravariant functor to commutative real
algebras is fully faithful, with preimage given by reading coordinate functions.
In dimension zero, evaluation gives `Functions 0 ≃ₐ[ℝ] ℝ` and
`Functions 0 ⊗[ℝ] A ≃ₐ[ℝ] A`.

The character theorem above is the Cartesian case of "Milnor's exercise", recorded
in A. Kock, *Synthetic Differential Geometry*, 2nd ed., Cambridge University Press
(2006), §III.5, Theorem 5.7. The fully faithful smooth-function functor is the
Cartesian case of Corollary 5.8 in the same section.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Manifold TensorProduct

namespace SyntheticDifferentialGeometry.Smooth.CartesianSpace

/-- For `X : CartesianSpace`, Mathlib's real algebra
`C^∞⟮𝓘(ℝ, X.Carrier), X.Carrier; ℝ⟯` of smooth real functions on its carrier. -/
abbrev Functions (X : CartesianSpace) := C^∞⟮𝓘(ℝ, X.Carrier), X.Carrier; ℝ⟯

/-- For `X : CartesianSpace` and `i : Fin X.dimension`, the smooth coordinate
function `x ↦ x i` on `X.Carrier`. -/
def coordinate (X : CartesianSpace) (i : Fin X.dimension) : Functions X :=
  ⟨fun x ↦ x i, (contDiff_euclidean.mp contDiff_id i).contMDiff⟩

/-- The `i`th coordinate function sends `x` to `x i`. -/
@[simp]
lemma coordinate_apply (X : CartesianSpace) (i : Fin X.dimension) (x : X.Carrier) :
    coordinate X i x = x i := rfl

/-- For `x : X.Carrier`, the evaluation real-algebra map
`Functions X →ₐ[ℝ] ℝ` with value `f ↦ f x`. -/
def evaluation {X : CartesianSpace} (x : X.Carrier) : Functions X →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : X.Carrier ↦ ℝ) x).comp ContMDiffMap.coeFnAlgHom

/-- Evaluation at `x` sends `f` to `f x`. -/
@[simp]
lemma evaluation_apply {X : CartesianSpace} (x : X.Carrier) (f : Functions X) :
    evaluation x f = f x := rfl

/-- For a real-algebra map `χ : Functions X →ₐ[ℝ] ℝ`, the point of `X.Carrier`
whose `i`th coordinate is `χ (coordinate X i)`. -/
def pointOfCharacter {X : CartesianSpace} (χ : Functions X →ₐ[ℝ] ℝ) : X.Carrier :=
  WithLp.toLp 2 fun i ↦ χ (coordinate X i)

private def witness {X : CartesianSpace} (χ : Functions X →ₐ[ℝ] ℝ)
    (g : Functions X) : Functions X :=
  (g - algebraMap ℝ (Functions X) (χ g)) ^ 2 +
    ∑ i, (coordinate X i - algebraMap ℝ (Functions X) (χ (coordinate X i))) ^ 2

private lemma witness_apply {X : CartesianSpace} (χ : Functions X →ₐ[ℝ] ℝ)
    (g : Functions X) (z : X.Carrier) :
    witness χ g z = (g z - χ g)^2 + ∑ i, (z i - χ (coordinate X i))^2 := by
  change evaluation z (witness χ g) = _
  simp [witness, map_add, map_sum, map_pow, map_sub, evaluation]

private lemma witness_ne_zero {X : CartesianSpace} (χ : Functions X →ₐ[ℝ] ℝ)
    (g : Functions X) (hne : χ g ≠ g (pointOfCharacter χ)) (z : X.Carrier) :
    witness χ g z ≠ 0 := by
  intro hz
  rw [witness_apply] at hz
  obtain ⟨hg, hc⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hz
  have hcoord (i : Fin X.dimension) : z i - χ (coordinate X i) = 0 :=
    (Finset.sum_sq_eq_zero_iff _ _).mp hc i (Finset.mem_univ i)
  have hpoint : z = pointOfCharacter χ := by
    ext i
    exact sub_eq_zero.mp (hcoord i)
  exact hne ((sub_eq_zero.mp (sq_eq_zero_iff.mp hg)).symm.trans (congrArg g hpoint))

/-- For every real-algebra map `χ : Functions X →ₐ[ℝ] ℝ` and every smooth `g`,
`χ g = g (pointOfCharacter χ)`. No continuity hypothesis on `χ` is assumed. -/
lemma character_eq_evaluation {X : CartesianSpace} (χ : Functions X →ₐ[ℝ] ℝ)
    (g : Functions X) : χ g = g (pointOfCharacter χ) := by
  by_contra hne
  let w := witness χ g
  have hw : ∀ z, w z ≠ 0 := witness_ne_zero χ g hne
  let wi : Functions X := ⟨fun z ↦ (w z)⁻¹, (w.contMDiff.contDiff.inv hw).contMDiff⟩
  have hm : w * wi = 1 := by
    ext z
    exact mul_inv_cancel₀ (hw z)
  have hχ : χ w = 0 := by simp [w, witness]
  have h := congrArg χ hm
  rw [map_mul, hχ, zero_mul, map_one] at h
  exact zero_ne_one h

/-- A tuple `c : Fin Y.dimension → Functions X` of smooth functions determines the
smooth map `X ⟶ Y` sending `x` to the point with coordinates `i ↦ c i x`. -/
def mapOfCoordinates (X Y : CartesianSpace) (c : Fin Y.dimension → Functions X) : X ⟶ Y :=
  ⟨fun x ↦ WithLp.toLp 2 fun i ↦ c i x,
    (contDiff_euclidean.mpr fun i ↦ (c i).contMDiff.contDiff).contMDiff⟩

/-- The `i`th coordinate of `mapOfCoordinates X Y c` at `x` is `c i x`. -/
@[simp]
lemma mapOfCoordinates_apply (X Y : CartesianSpace) (c : Fin Y.dimension → Functions X)
    (x : X.Carrier) (i : Fin Y.dimension) : mapOfCoordinates X Y c x i = c i x := rfl

/-- For a real-algebra map `φ : Functions Y →ₐ[ℝ] Functions X`, the smooth map
`X ⟶ Y` with coordinate functions `i ↦ φ (coordinate Y i)`. -/
def mapOfAlgHom {X Y : CartesianSpace} (φ : Functions Y →ₐ[ℝ] Functions X) : X ⟶ Y :=
  mapOfCoordinates X Y fun i ↦ φ (coordinate Y i)

/-- For every real-algebra map `φ : Functions Y →ₐ[ℝ] Functions X`,
precomposition by `mapOfAlgHom φ` is `φ`. No continuity of `φ` is assumed. -/
lemma precomp_mapOfAlgHom {X Y : CartesianSpace} (φ : Functions Y →ₐ[ℝ] Functions X) :
    ContMDiffMap.compRightAlgHom ℝ ℝ (mapOfAlgHom φ) = φ := by
  ext g x
  exact (character_eq_evaluation ((evaluation x).comp φ) g).symm

/-- For a smooth map `f : X ⟶ Y`, reconstructing it from precomposition by `f`
returns `f`. -/
lemma mapOfAlgHom_precomp {X Y : CartesianSpace} (f : X ⟶ Y) :
    mapOfAlgHom (ContMDiffMap.compRightAlgHom ℝ ℝ f) = f := by
  apply ContMDiffMap.ext
  intro x
  ext i
  rfl

/-- The real-algebra equivalence `Functions 0 ≃ₐ[ℝ] ℝ` given by evaluation at the
zero vector; its inverse sends `r` to the constant function `r`. -/
def functionsZeroAlgEquiv : Functions (0 : CartesianSpace) ≃ₐ[ℝ] ℝ :=
  AlgEquiv.ofBijective (evaluation (0 : (0 : CartesianSpace).Carrier))
    ⟨fun f g h ↦ ContMDiffMap.ext fun x ↦ by
        change f 0 = g 0 at h
        rw [Subsingleton.elim x 0]
        exact h,
      fun r ↦ ⟨ContMDiffMap.const r, rfl⟩⟩

/-- For a commutative real algebra `A` in any universe, the real-algebra equivalence
`Functions 0 ⊗[ℝ] A ≃ₐ[ℝ] A` sending `f ⊗ a` to `f 0 • a`; its inverse sends `a`
to `1 ⊗ a`. -/
def functionsZeroTensorAlgEquiv (A : Type*) [CommRing A] [Algebra ℝ A] :
    Functions (0 : CartesianSpace) ⊗[ℝ] A ≃ₐ[ℝ] A :=
  (Algebra.TensorProduct.congr functionsZeroAlgEquiv (AlgEquiv.refl : A ≃ₐ[ℝ] A)).trans
    (Algebra.TensorProduct.lid ℝ A)

/-- On a pure tensor, `functionsZeroTensorAlgEquiv A (f ⊗ a) = f 0 • a`. -/
@[simp]
lemma functionsZeroTensorAlgEquiv_tmul (A : Type*) [CommRing A] [Algebra ℝ A]
    (f : Functions (0 : CartesianSpace)) (a : A) :
    functionsZeroTensorAlgEquiv A (f ⊗ₜ[ℝ] a) = f 0 • a := by
  change Algebra.TensorProduct.lid ℝ A (functionsZeroAlgEquiv f ⊗ₜ[ℝ] a) = _
  rw [Algebra.TensorProduct.lid_tmul]
  rfl

open CategoryTheory in
/-- The functor `CartesianSpace ⥤ (CommAlgCat ℝ)ᵒᵖ` sending `X` to `Functions X`
and `f` to precomposition `g ↦ g.comp f`. -/
def toCommAlgCatOp : CartesianSpace ⥤ (CommAlgCat.{0} ℝ)ᵒᵖ where
  obj X := Opposite.op (CommAlgCat.of ℝ (Functions X))
  map f := (CommAlgCat.ofHom (ContMDiffMap.compRightAlgHom ℝ ℝ f)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    ext g x
    rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext h x
    rfl

open CategoryTheory in
/-- The fully faithful structure on `toCommAlgCatOp` with preimage
`φ ↦ mapOfAlgHom φ`. -/
def toCommAlgCatOpFullyFaithful : toCommAlgCatOp.FullyFaithful where
  preimage f := mapOfAlgHom f.unop.hom
  map_preimage f := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    exact precomp_mapOfAlgHom f.unop.hom
  preimage_map f := mapOfAlgHom_precomp f

open CategoryTheory in
/-- The smooth-function functor is full, as supplied by its constructed
fully-faithful witness. -/
instance : toCommAlgCatOp.Full := toCommAlgCatOpFullyFaithful.full

open CategoryTheory in
/-- The smooth-function functor is faithful, as supplied by its constructed
fully-faithful witness. -/
instance : toCommAlgCatOp.Faithful := toCommAlgCatOpFullyFaithful.faithful

end SyntheticDifferentialGeometry.Smooth.CartesianSpace
