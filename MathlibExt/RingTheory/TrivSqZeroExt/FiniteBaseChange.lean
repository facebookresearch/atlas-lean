/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.RingTheory.TensorProduct.FiniteBasis

/-!
# Scalar extension of finite trivial square-zero algebras

The finite trivial square-zero algebra `K ⊕ (ι → K)` has a basis indexed by `Option ι`: `none`
records the scalar part and `some i` records the `i`th square-zero coefficient. Over a
commutative `K`-algebra `A`, the canonical `A`-algebra equivalence sends `a ⊗ₜ (c, v)` to
`(a * c, i ↦ a * v i)` with coefficients mapped to `A`. A matrix over `K` acting on the
square-zero part commutes with scalar extension, with its entries mapped to `A`. Rectangular
matrices allow restrictions to axes, the diagonal, and weighted linear reparametrizations.
-/

@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct
open Module

namespace TrivSqZeroExt

variable {K A B ι κ : Type*} [CommRing K] [CommRing A] [CommRing B]

/-- The ring homomorphism on trivial square-zero algebras applying `f` to the constant term and
to each infinitesimal coefficient. This map does not require a finite index type. -/
def mapCoefficients (f : A →+* B) (ι : Type*) :
    TrivSqZeroExt A (ι → A) →+* TrivSqZeroExt B (ι → B) where
  toFun z := (f z.fst, fun i ↦ f (z.snd i))
  map_zero' := TrivSqZeroExt.ext (map_zero f) (funext fun _ ↦ map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (funext fun _ ↦ map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (funext fun _ ↦ map_add f _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) <| funext fun i ↦ show
    f (x.fst * y.snd i + x.snd i * y.fst) = f x.fst * f (y.snd i) + f (x.snd i) * f y.fst by
      rw [map_add, map_mul, map_mul]

/-- The constant coordinate of `mapCoefficients f ι z` is `f z.fst`. -/
@[simp]
lemma fst_mapCoefficients (f : A →+* B) (z : TrivSqZeroExt A (ι → A)) :
    (mapCoefficients f ι z).fst = f z.fst := rfl

/-- The `i`th infinitesimal coordinate of `mapCoefficients f ι z` is `f (z.snd i)`. -/
@[simp]
lemma snd_mapCoefficients (f : A →+* B) (z : TrivSqZeroExt A (ι → A)) (i : ι) :
    (mapCoefficients f ι z).snd i = f (z.snd i) := rfl

/-- The `A`-linear coordinates of `(c,v)`: `c` at `none` and `v i` at `some i`. -/
def coefficientEquiv (A ι : Type*) [CommRing A] :
    TrivSqZeroExt A (ι → A) ≃ₗ[A] (Option ι → A) where
  toFun z := fun i ↦ i.elim z.fst z.snd
  invFun v := (v none, fun i ↦ v (some i))
  left_inv _ := rfl
  right_inv v := funext fun i ↦ by cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by cases i <;> rfl

/-- The basis of the finite trivial square-zero algebra with coordinate `none` the constant
coefficient and coordinate `some i` the `i`th infinitesimal coefficient. -/
def finiteBasis (A ι : Type*) [CommRing A] [Finite ι] :
    Basis (Option ι) A (TrivSqZeroExt A (ι → A)) :=
  Basis.ofEquivFun (coefficientEquiv A ι)

/-- Coordinate `none` in the finite square-zero basis is the constant coefficient. -/
@[simp]
lemma finiteBasis_repr_none [Finite ι] (z : TrivSqZeroExt A (ι → A)) :
    (finiteBasis A ι).repr z none = z.fst := rfl

/-- Coordinate `some i` in the finite square-zero basis is the `i`th infinitesimal coefficient. -/
@[simp]
lemma finiteBasis_repr_some [Finite ι] (z : TrivSqZeroExt A (ι → A)) (i : ι) :
    (finiteBasis A ι).repr z (some i) = z.snd i := rfl

/-- The vector at the constant index in the finite square-zero basis is the unit. -/
@[simp]
lemma finiteBasis_none [Finite ι] : finiteBasis A ι none = 1 := by
  apply (finiteBasis A ι).repr.injective
  ext i
  cases i <;> simp

/-- The vector at index `some i` in the finite square-zero basis has zero constant term and
infinitesimal coefficient `1` at `i` and `0` elsewhere. -/
@[simp]
lemma finiteBasis_some [Finite ι] [DecidableEq ι] (i : ι) :
    finiteBasis A ι (some i) = inr (Pi.single i 1) := by
  apply (finiteBasis A ι).repr.injective
  ext j
  cases j <;> simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

variable (K A ι) [Algebra K A]

private def fromScalar : TrivSqZeroExt K (ι → K) →ₐ[K] TrivSqZeroExt A (ι → A) where
  __ := mapCoefficients (algebraMap K A) ι
  commutes' c := by
    apply TrivSqZeroExt.ext
    · rfl
    · funext i
      exact map_zero (algebraMap K A)

private def baseChangeHom : A ⊗[K] TrivSqZeroExt K (ι → K) →ₐ[A] TrivSqZeroExt A (ι → A) :=
  AlgHom.liftEquiv K A _ _ (fromScalar K A ι)

private lemma baseChangeHom_tmul (a : A) (z : TrivSqZeroExt K (ι → K)) :
    baseChangeHom K A ι (a ⊗ₜ[K] z) =
      (a * algebraMap K A z.fst, fun i ↦ a * algebraMap K A (z.snd i)) := rfl

/-- Scalar extension of the trivial square-zero algebra on finitely many coordinates is the
trivial square-zero algebra on the same coordinates over `A`. The equivalence sends
`a ⊗ₜ (c, v)` to `(a * algebraMap K A c, i ↦ a * algebraMap K A (v i))`. -/
@[no_expose]
def finiteBaseChange [Finite ι] :
    A ⊗[K] TrivSqZeroExt K (ι → K) ≃ₐ[A] TrivSqZeroExt A (ι → A) := by
  let e := ((finiteBasis K ι).baseChange A).equivFun.trans (coefficientEquiv A ι).symm
  refine AlgEquiv.ofBijective (baseChangeHom K A ι) ?_
  suffices h : ∀ z, baseChangeHom K A ι z = e z by
    simpa only [show ⇑(baseChangeHom K A ι) = ⇑e from funext h] using e.bijective
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a z =>
    rw [baseChangeHom_tmul]
    apply TrivSqZeroExt.ext
    · change a * algebraMap K A z.fst = ((finiteBasis K ι).baseChange A).equivFun (a ⊗ₜ[K] z) none
      rw [Module.Basis.baseChange_equivFun_tmul, finiteBasis_repr_none, mul_comm]
    · funext i
      change a * algebraMap K A (z.snd i) =
        ((finiteBasis K ι).baseChange A).equivFun (a ⊗ₜ[K] z) (some i)
      rw [Module.Basis.baseChange_equivFun_tmul, finiteBasis_repr_some, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The finite square-zero scalar-extension equivalence evaluates a pure tensor by multiplying
both its mapped scalar coefficient and every mapped infinitesimal coefficient by `a`. -/
@[simp]
lemma finiteBaseChange_tmul [Finite ι] (a : A) (z : TrivSqZeroExt K (ι → K)) :
    finiteBaseChange K A ι (a ⊗ₜ[K] z) =
      (a * algebraMap K A z.fst, fun i ↦ a * algebraMap K A (z.snd i)) :=
  baseChangeHom_tmul K A ι a z

/-- The finite square-zero equivalence commutes with the augmentation: its constant term is the
scalar extension of the original constant projection. -/
lemma fst_finiteBaseChange [Finite ι] (z : A ⊗[K] TrivSqZeroExt K (ι → K)) :
    (finiteBaseChange K A ι z).fst = (fstHom K K (ι → K)).baseChangeAugmentation A z := by
  induction z using TensorProduct.inductionOn with
  | tmul => simp
  | add x y hx hy => simp [hx, hy]

/-- The finite square-zero equivalence is natural for `K`-algebra homomorphisms: mapping the
scalar tensor factor maps all constant and infinitesimal coefficients. -/
lemma finiteBaseChange_natural [Finite ι] [Algebra K B] (f : A →ₐ[K] B)
    (z : A ⊗[K] TrivSqZeroExt K (ι → K)) :
    finiteBaseChange K B ι (Algebra.TensorProduct.map f (AlgHom.id K _) z) =
      mapCoefficients f.toRingHom ι (finiteBaseChange K A ι z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a z =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      finiteBaseChange_tmul, finiteBaseChange_tmul]
    apply TrivSqZeroExt.ext
    · change f a * algebraMap K B z.fst = f (a * algebraMap K A z.fst)
      rw [map_mul, f.commutes]
    · funext i
      change f a * algebraMap K B (z.snd i) = f (a * algebraMap K A (z.snd i))
      rw [map_mul, f.commutes]
  | add x y hx hy => simp [hx, hy]

/-- Reparametrizing the infinitesimal coordinates of a finite square-zero algebra by a matrix
commutes with base change if the matrix entries are mapped to the extended scalars. The
reparametrization preserves the constant term on both sides. -/
lemma finiteBaseChange_map_matrix [Fintype ι] [Finite κ] (m : Matrix κ ι K)
    (z : A ⊗[K] TrivSqZeroExt K (ι → K)) :
    finiteBaseChange K A κ (Algebra.TensorProduct.map (AlgHom.id K A)
      (TrivSqZeroExt.map m.mulVecLin) z) =
      TrivSqZeroExt.map (m.map (algebraMap K A)).mulVecLin
        (finiteBaseChange K A ι z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a z =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      finiteBaseChange_tmul, finiteBaseChange_tmul]
    let t : TrivSqZeroExt A (ι → A) :=
      (a * algebraMap K A z.fst, fun i ↦ a * algebraMap K A (z.snd i))
    let mK := m.mulVecLin
    let mA := (m.map (algebraMap K A)).mulVecLin
    apply TrivSqZeroExt.ext
    · change a * algebraMap K A (TrivSqZeroExt.map mK z).fst = (TrivSqZeroExt.map mA t).fst
      rw [fst_map, fst_map]
      rfl
    · funext j
      change a * algebraMap K A ((TrivSqZeroExt.map mK z).snd j) = (TrivSqZeroExt.map mA t).snd j
      rw [snd_map, snd_map]
      change a * algebraMap K A (∑ i, m j i * z.snd i) =
        ∑ i, algebraMap K A (m j i) * (a * algebraMap K A (z.snd i))
      simp only [map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  | add x y hx hy => simp [hx, hy]

end TrivSqZeroExt

namespace DualNumber

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]

/-- The `S`-algebra equivalence from `DualNumber S` to `TrivSqZeroExt S (Unit → S)`
sending `(c, d)` to `(c, fun _ ↦ d)`. -/
def asUnitExtension (S : Type*) [CommRing S] :
    DualNumber S ≃ₐ[S] TrivSqZeroExt S (Unit → S) :=
  let e := LinearEquiv.funUnique Unit S S
  AlgEquiv.ofAlgHom (TrivSqZeroExt.map e.symm.toLinearMap) (TrivSqZeroExt.map e.toLinearMap)
    (by
      rw [← TrivSqZeroExt.map_comp_map]
      have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
        LinearMap.ext e.symm_apply_apply
      rw [h, TrivSqZeroExt.map_id])
    (by
      rw [← TrivSqZeroExt.map_comp_map]
      have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext e.apply_symm_apply
      rw [h, TrivSqZeroExt.map_id])

/-- The dual-number case of finite square-zero scalar extension is the `A`-algebra equivalence
`A ⊗[K] DualNumber K ≃ₐ[A] DualNumber A` preserving the infinitesimal generator. -/
def baseChange : A ⊗[K] DualNumber K ≃ₐ[A] DualNumber A :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (asUnitExtension K)).trans
    ((TrivSqZeroExt.finiteBaseChange K A Unit).trans (asUnitExtension A).symm)

/-- On a pure tensor `a ⊗ₜ (c + d ε)`, dual-number scalar extension sends the constant and
infinitesimal coefficients to `a * algebraMap K A c` and `a * algebraMap K A d`. -/
@[simp]
lemma baseChange_tmul (a : A) (z : DualNumber K) :
    baseChange K A (a ⊗ₜ[K] z) = (a * algebraMap K A z.fst, a * algebraMap K A z.snd) := by
  let out : DualNumber A := (a * algebraMap K A z.fst, a * algebraMap K A z.snd)
  let t : TrivSqZeroExt A (Unit → A) :=
    (a * algebraMap K A z.fst, fun _ ↦ a * algebraMap K A z.snd)
  change baseChange K A (a ⊗ₜ[K] z) = out
  suffices (asUnitExtension A).symm t = out by
    let input : TrivSqZeroExt K (Unit → K) := (z.fst, fun _ ↦ z.snd)
    have hz : asUnitExtension K z = input :=
      TrivSqZeroExt.ext (TrivSqZeroExt.fst_map _ z) (TrivSqZeroExt.snd_map _ z)
    rw [baseChange, AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul]
    change (asUnitExtension A).symm
      (TrivSqZeroExt.finiteBaseChange K A Unit (a ⊗ₜ[K] asUnitExtension K z)) = out
    rw [hz, TrivSqZeroExt.finiteBaseChange_tmul]
    exact this
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map (LinearEquiv.funUnique Unit A A).toLinearMap t
  · exact TrivSqZeroExt.snd_map (LinearEquiv.funUnique Unit A A).toLinearMap t

/-- Scalar extension sends `1 ⊗ₜ ε` to the dual-number infinitesimal `ε`. -/
@[simp]
lemma baseChange_eps : baseChange K A (1 ⊗ₜ[K] (ε : DualNumber K)) = (ε : DualNumber A) := by
  rw [baseChange_tmul]
  exact TrivSqZeroExt.ext (by simp) (by simp)

end DualNumber
