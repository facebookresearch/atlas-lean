/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Evaluation
public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Finite Taylor families on real Cartesian spaces

Let `W` be a finite-dimensional commutative real algebra with augmentation `ε` and a supplied
bound `k` such that `(ker ε)^(k+1) = 0`. A coordinate tuple in the tensor algebra of smooth
scalar functions with `W` determines a unique real algebra homomorphism from smooth functions
on real Euclidean space. Its pointwise values are the order-`k` Taylor evaluations at the body
of the tuple, on the nilpotent differences from that body. The coefficients in any finite basis
are smooth; tensor reconstruction and point separation give the algebra laws and uniqueness.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor MvPolynomial

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" m ")" => EuclideanSpace ℝ (Fin m)
local notation "S(" m ")" => smoothFunctions E(m)
local notation "F(" m ", " W ")" => S(m) ⊗[ℝ] W

variable {b d n : ℕ} {W W' ι ι' : Type*}
  [CommRing W] [Algebra ℝ W] [CommRing W'] [Algebra ℝ W']

/-- The smooth scalar function obtained by applying the augmentation to the coefficient
factor of a Cartesian family. -/
def familyAugmentation (ε : W →ₐ[ℝ] ℝ) (b : ℕ) : F(b, W) →ₐ[ℝ] S(b) :=
  (Algebra.TensorProduct.rid ℝ ℝ S(b)).toAlgHom.comp
    (Algebra.TensorProduct.map (.id ℝ _) ε)

/-- The augmented scalar function at a point is the augmentation of the evaluated family. -/
theorem familyAugmentation_apply (ε : W →ₐ[ℝ] ℝ) (z : F(b, W)) (x : E(b)) :
    (familyAugmentation ε b z).val x = ε (S(b).tensorEval W x z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f w =>
    change ε w * f.val x = _
    simp [smul_eq_mul, mul_comm]
  | add z w hz hw =>
    simp only [map_add, Subalgebra.coe_add, Pi.add_apply, hz, hw]

/-- The body of a Cartesian coordinate tuple is given pointwise by the augmented coordinates. -/
def familyBody (ε : W →ₐ[ℝ] ℝ) (coords : Fin n → F(b, W)) (x : E(b)) : E(n) :=
  WithLp.toLp 2 (fun i ↦ (familyAugmentation ε b (coords i)).val x)

@[simp]
theorem familyBody_apply (ε : W →ₐ[ℝ] ℝ) (coords : Fin n → F(b, W)) (x : E(b)) (i : Fin n) :
    familyBody ε coords x i = ε (S(b).tensorEval W x (coords i)) :=
  familyAugmentation_apply ε (coords i) x

/-- The body of an arbitrary tuple of smooth tensor families is a globally smooth map. -/
theorem contDiff_familyBody (ε : W →ₐ[ℝ] ℝ) (coords : Fin n → F(b, W)) :
    ContDiff ℝ ∞ (familyBody ε coords) := by
  apply contDiff_piLp'
  intro i
  exact (familyAugmentation ε b (coords i)).property

/-- Precompose smooth functions with a globally smooth map of real Cartesian spaces. -/
def smoothPullback (g : E(d) → E(b)) (hg : ContDiff ℝ ∞ g) : S(b) →ₐ[ℝ] S(d) :=
  S(b).functionPrecomp S(d) g (fun f ↦ (show ContDiff ℝ ∞ f.val from f.property).comp hg)

@[simp]
theorem smoothPullback_apply (g : E(d) → E(b)) (hg : ContDiff ℝ ∞ g) (f : S(b)) (x : E(d)) :
    (smoothPullback g hg f).val x = f.val (g x) := by rfl

/-- Point evaluation after smooth base change and a coefficient homomorphism equals evaluation
at the image parameter followed by the coefficient homomorphism. -/
theorem tensorEval_comp_map_smoothPullback (g : E(d) → E(b)) (hg : ContDiff ℝ ∞ g)
    (η : W →ₐ[ℝ] W') (x : E(d)) :
    (S(d).tensorEval W' x).comp (Algebra.TensorProduct.map (smoothPullback g hg) η) =
      η.comp (S(b).tensorEval W (g x)) :=
  S(b).tensorEval_comp_map_precomp S(d) g
    (fun f ↦ (show ContDiff ℝ ∞ f.val from f.property).comp hg) η x

/-- Add the component functions of a smooth map to the given offsets, where each offset is
specified by its family of scalar functions in the coefficient basis. No augmentation or
nilpotence condition on the offsets is imposed by this constructor. -/
def coordinatesWithBody [Finite ι] (basis : Module.Basis ι ℝ W)
    (body : E(b) → E(n)) (hbody : ContDiff ℝ ∞ body) (offset : Fin n → ι → S(b)) :
    Fin n → F(b, W) := fun i ↦
  (smoothPullback body hbody (increment (0 : E(n)) i) ⊗ₜ[ℝ] (1 : W)) +
    ((basis.baseChange S(b)).equivFun).symm (offset i)

@[simp]
theorem coordinatesWithBody_apply [Finite ι] (basis : Module.Basis ι ℝ W)
    (body : E(b) → E(n)) (hbody : ContDiff ℝ ∞ body) (offset : Fin n → ι → S(b)) (i : Fin n) :
    coordinatesWithBody basis body hbody offset i =
      (smoothPullback body hbody (increment (0 : E(n)) i) ⊗ₜ[ℝ] (1 : W)) +
        ((basis.baseChange S(b)).equivFun).symm (offset i) := by rfl

/-- If the offsets have zero augmentation, the assembled tuple has the prescribed body. -/
theorem familyBody_coordinatesWithBody [Finite ι] (basis : Module.Basis ι ℝ W)
    (ε : W →ₐ[ℝ] ℝ) (body : E(b) → E(n)) (hbody : ContDiff ℝ ∞ body)
    (offset : Fin n → ι → S(b))
    (hzero : ∀ i, familyAugmentation ε b (((basis.baseChange S(b)).equivFun).symm (offset i)) = 0) :
    familyBody ε (coordinatesWithBody basis body hbody offset) = body := by
  funext x
  apply (WithLp.ofLp_injective 2)
  funext i
  change familyBody ε (coordinatesWithBody basis body hbody offset) x i = body x i
  rw [familyBody_apply]
  simp only [coordinatesWithBody, map_add, Subalgebra.tensorEval_tmul, map_smul, map_one,
    smul_eq_mul, mul_one, ← familyAugmentation_apply, hzero,
    Subalgebra.coe_zero, Pi.zero_apply, add_zero, smoothPullback_apply]
  change (body x - 0) i = body x i
  rw [sub_zero]

private def derivativeCoefficient (k : ℕ) (f : S(n)) (body : E(b) → E(n))
    (hbody : ContDiff ℝ ∞ body) (u : Fin k → Fin n) : S(b) :=
  ⟨fun x ↦ (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f.val (body x)
      (fun i ↦ EuclideanSpace.single (u i) 1), by
    let ev := ContinuousMultilinearMap.apply (𝕜 := ℝ) (F := ℝ) (fun _ : Fin k ↦ E(n))
      (fun i ↦ EuclideanSpace.single (u i) (1 : ℝ))
    have hf : ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞) + (↑k : WithTop ℕ∞)) f.val := by
      simpa only [← WithTop.coe_natCast, ← WithTop.coe_add, top_add] using
        (show ContDiff ℝ ∞ f.val from f.property)
    have hd := hf.iteratedFDeriv_right' (m := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (i := k)
    exact contDiff_const.mul (ev.contDiff.comp (hd.comp hbody))⟩

private def difference (ε : W →ₐ[ℝ] ℝ) (z : F(b, W)) : F(b, W) :=
  z + ((-familyAugmentation ε b z) ⊗ₜ[ℝ] (1 : W))

private theorem eval_difference (ε : W →ₐ[ℝ] ℝ) (z : F(b, W)) (x : E(b)) :
    S(b).tensorEval W x (difference ε z) =
      S(b).tensorEval W x z - algebraMap ℝ W (ε (S(b).tensorEval W x z)) := by
  simp only [difference, map_add, Subalgebra.tensorEval_tmul, Subalgebra.coe_neg, Pi.neg_apply,
    neg_smul, familyAugmentation_apply, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]

private def tensorTaylor (ε : W →ₐ[ℝ] ℝ) (k : ℕ) (coords : Fin n → F(b, W))
    (f : S(n)) : F(b, W) :=
  ∑ m ∈ Finset.range (k + 1), ∑ u : Fin m → Fin n,
    (derivativeCoefficient m f (familyBody ε coords) (contDiff_familyBody ε coords) u ⊗ₜ[ℝ]
      (1 : W)) * ∏ j, difference ε (coords (u j))

private theorem eval_tensorTaylor (ε : W →ₐ[ℝ] ℝ) (k : ℕ) (coords : Fin n → F(b, W))
    (hk : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) (f : S(n)) (x : E(b)) :
    S(b).tensorEval W x (tensorTaylor ε k coords f) =
      evaluateAugmented ε k (fun i ↦ S(b).tensorEval W x (coords i)) hk f := by
  rw [evaluateAugmented_apply, polynomial]
  have hbody : familyBody ε coords x = WithLp.toLp 2
      (fun i ↦ ε (S(b).tensorEval W x (coords i))) := by
    apply (WithLp.ofLp_injective 2)
    funext i
    exact familyBody_apply ε coords x i
  simp only [tensorTaylor, map_sum, homogeneous, diagonalPolynomial, map_smul,
    Subalgebra.tensorEval_tmul, map_mul, map_prod, eval_difference, aeval_C, aeval_X]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [derivativeCoefficient, hbody, Algebra.smul_def, map_mul, mul_one, mul_assoc]

section Evaluation

variable [Finite ι] (basis : Module.Basis ι ℝ W)
variable (ε : W →ₐ[ℝ] ℝ) (k : ℕ) (hk : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥)
variable (coords : Fin n → F(b, W))

/-- The smooth coefficient of the pointwise order-`k` Taylor value in a chosen finite basis
of `W`, for an augmentation `ε` with `(ker ε)^(k+1) = 0`. The derivative coefficients of the
finite Taylor sum are smooth in the body map, and evaluation of a tensor commutes with
expansion in the coefficient basis. -/
def familyTaylorCoefficient (f : S(n)) (j : ι) : S(b) := by
  refine ⟨fun x ↦ basis.repr
    (evaluateAugmented ε k (fun i ↦ S(b).tensorEval W x (coords i)) hk f) j, ?_⟩
  have h := ((basis.baseChange S(b)).equivFun (tensorTaylor ε k coords f) j).property
  convert h using 1
  funext x
  rw [Module.Basis.equivFun_apply, S(b).baseChange_repr_apply_eval, eval_tensorTaylor ε k coords hk]

@[simp]
theorem familyTaylorCoefficient_apply (f : S(n)) (j : ι) (x : E(b)) :
    (familyTaylorCoefficient basis ε k hk coords f j).val x =
      basis.repr (evaluateAugmented ε k (fun i ↦ S(b).tensorEval W x (coords i)) hk f) j := by rfl

private def familyValue (f : S(n)) : F(b, W) :=
  ((basis.baseChange S(b)).equivFun).symm (familyTaylorCoefficient basis ε k hk coords f)

private theorem eval_familyValue (f : S(n)) (x : E(b)) :
    S(b).tensorEval W x (familyValue basis ε k hk coords f) =
      evaluateAugmented ε k (fun i ↦ S(b).tensorEval W x (coords i)) hk f := by
  apply basis.repr.injective
  ext j
  have h : ((basis.baseChange S(b)).equivFun (familyValue basis ε k hk coords f) j).val x =
      basis.repr (S(b).tensorEval W x (familyValue basis ε k hk coords f)) j := by
    simpa only [Module.Basis.equivFun_apply] using
      (S(b).baseChange_repr_apply_eval basis (familyValue basis ε k hk coords f) x j)
  rw [← h, familyValue, LinearEquiv.apply_symm_apply]
  rfl

/-- Given a finite basis of `W` and an augmentation `ε` with `(ker ε)^(k+1) = 0`, evaluate a
smooth function on the specified coordinate tuple in `C∞(ℝᵇ) ⊗[ℝ] W`. This algebra homomorphism
reconstructs the tensor from its smooth finite-basis coefficients. Its algebra laws are verified
by evaluation at all base points. -/
def evaluateFamily : S(n) →ₐ[ℝ] F(b, W) where
  toFun := familyValue basis ε k hk coords
  map_one' := S(b).tensorEval_ext basis fun x ↦ by simp [eval_familyValue]
  map_mul' f g := S(b).tensorEval_ext basis fun x ↦ by simp [eval_familyValue]
  map_zero' := S(b).tensorEval_ext basis fun x ↦ by simp [eval_familyValue]
  map_add' f g := S(b).tensorEval_ext basis fun x ↦ by simp [eval_familyValue]
  commutes' r := S(b).tensorEval_ext basis fun x ↦ by
    simp [eval_familyValue, Algebra.algebraMap_eq_smul_one]

/-- Evaluating the family at a parameter point is exactly the finite Taylor evaluation in `W`
on the coordinate tuple at that point. -/
theorem tensorEval_comp_evaluateFamily (x : E(b)) :
    (S(b).tensorEval W x).comp (evaluateFamily basis ε k hk coords) =
      evaluateAugmented ε k (fun i ↦ S(b).tensorEval W x (coords i)) hk :=
  AlgHom.ext (fun f ↦ eval_familyValue basis ε k hk coords f x)

/-- When a tuple is assembled from a smooth body and zero-augmentation offsets, the pointwise
formula is the Taylor polynomial at the prescribed body evaluated on those very offsets. -/
theorem tensorEval_evaluateFamily_withBody (body : E(b) → E(n)) (hbody : ContDiff ℝ ∞ body)
    (offset : Fin n → ι → S(b))
    (hzero : ∀ i, familyAugmentation ε b (((basis.baseChange S(b)).equivFun).symm (offset i)) = 0)
    (f : S(n)) (x : E(b)) :
    S(b).tensorEval W x
        (evaluateFamily basis ε k hk (coordinatesWithBody basis body hbody offset) f) =
      aeval (fun i ↦ S(b).tensorEval W x (((basis.baseChange S(b)).equivFun).symm (offset i)))
        (polynomial k f.val (body x)) := by
  let tuple := coordinatesWithBody basis body hbody offset
  have h := AlgHom.congr_fun (tensorEval_comp_evaluateFamily basis ε k hk tuple x) f
  change S(b).tensorEval W x (evaluateFamily basis ε k hk tuple f) = _
  simp only [AlgHom.comp_apply] at h
  rw [h, evaluateAugmented_apply]
  have hbody' := familyBody_coordinatesWithBody basis ε body hbody offset hzero
  have hscalar (i : Fin n) : ε (S(b).tensorEval W x (tuple i)) = body x i := by
    rw [← familyBody_apply]
    exact congrArg (fun g : E(b) → E(n) ↦ g x i) hbody'
  have hinput (i : Fin n) : S(b).tensorEval W x (tuple i) =
      algebraMap ℝ W (body x i) +
        S(b).tensorEval W x (((basis.baseChange S(b)).equivFun).symm (offset i)) := by
    simp only [tuple, coordinatesWithBody, map_add, Subalgebra.tensorEval_tmul,
      Algebra.algebraMap_eq_smul_one, smoothPullback_apply]
    change (body x - 0) i • (1 : W) + _ = _
    rw [sub_zero]
  simp_rw [hscalar, hinput, add_sub_cancel_left]

/-- Expansion of a realized Taylor family in the coefficient basis gives its smooth pointwise
Taylor coefficients. -/
theorem tensorFunctionCoords_evaluateFamily (f : S(n)) :
    (basis.baseChange S(b)).equivFun (evaluateFamily basis ε k hk coords f) =
      familyTaylorCoefficient basis ε k hk coords f :=
  ((basis.baseChange S(b)).equivFun).apply_symm_apply _

/-- The realized family evaluates each ordinary smooth coordinate to its prescribed tensor. -/
@[simp]
theorem evaluateFamily_coordinate (i : Fin n) :
    evaluateFamily basis ε k hk coords (increment (0 : E(n)) i) = coords i := by
  apply S(b).tensorEval_ext basis
  intro x
  rw [show S(b).tensorEval W x (evaluateFamily basis ε k hk coords (increment (0 : E(n)) i)) =
      evaluateAugmented ε k (fun j ↦ S(b).tensorEval W x (coords j)) hk
        (increment (0 : E(n)) i) from AlgHom.congr_fun
          (tensorEval_comp_evaluateFamily basis ε k hk coords x) _]
  simp

/-- With a finite basis of `W` and an augmentation `ε` satisfying `(ker ε)^(k+1) = 0`, any
real algebra homomorphism into the smooth tensor family equals the constructed Taylor evaluator
for its coordinate values. -/
theorem evaluateFamily_unique (φ : S(n) →ₐ[ℝ] F(b, W))
    (hφ : ∀ i, φ (increment (0 : E(n)) i) = coords i) :
    φ = evaluateFamily basis ε k hk coords := by
  apply AlgHom.ext
  intro f
  apply S(b).tensorEval_ext basis
  intro x
  have h := evaluateAugmented_unique ε k (fun i ↦ S(b).tensorEval W x (coords i)) hk
    ((S(b).tensorEval W x).comp φ) (by intro i; rw [AlgHom.comp_apply, hφ])
  exact (AlgHom.congr_fun h f).trans
    (AlgHom.congr_fun (tensorEval_comp_evaluateFamily basis ε k hk coords x) f).symm

/-- For an augmented coefficient algebra `W` with a finite basis and `(ker ε)^(k+1) = 0`,
Cartesian coordinate tuples in the smooth tensor algebra classify all real algebra homomorphisms
into it from the Cartesian algebra of smooth scalar functions. The inverse is the pointwise
order-`k` Taylor family. -/
def familyCoordinateEquiv : (S(n) →ₐ[ℝ] F(b, W)) ≃ (Fin n → F(b, W)) where
  toFun φ i := φ (increment (0 : E(n)) i)
  invFun := evaluateFamily basis ε k hk
  left_inv φ := (evaluateFamily_unique basis ε k hk _ φ (fun _ ↦ rfl)).symm
  right_inv c := funext (evaluateFamily_coordinate basis ε k hk c)

@[simp]
theorem familyCoordinateEquiv_apply (φ : S(n) →ₐ[ℝ] F(b, W)) (i : Fin n) :
    familyCoordinateEquiv basis ε k hk φ i = φ (increment (0 : E(n)) i) := by rfl

@[simp]
theorem familyCoordinateEquiv_symm_apply :
    (familyCoordinateEquiv basis ε k hk).symm coords = evaluateFamily basis ε k hk coords := by rfl

/-- Taylor evaluation on a smooth tensor family is independent of the finite basis and valid
nilpotence bound. -/
theorem evaluateFamily_eq_of_orders {κ : Type*} [Finite κ] (basis' : Module.Basis κ ℝ W)
    (l : ℕ) (hl : RingHom.ker ε.toRingHom ^ (l + 1) = ⊥) :
    evaluateFamily basis ε k hk coords = evaluateFamily basis' ε l hl coords := by
  apply evaluateFamily_unique
  simp

/-- Precomposing the base along a smooth map and applying a coefficient algebra homomorphism
commutes with Taylor evaluation on the mapped tuple. The two coefficient algebras can use
independent valid nilpotence bounds and independent bases. -/
theorem map_evaluateFamily [Finite ι'] (basis' : Module.Basis ι' ℝ W')
    (ε' : W' →ₐ[ℝ] ℝ) (l : ℕ) (hl : RingHom.ker ε'.toRingHom ^ (l + 1) = ⊥)
    (g : E(d) → E(b)) (hg : ContDiff ℝ ∞ g) (η : W →ₐ[ℝ] W') :
    (Algebra.TensorProduct.map (smoothPullback g hg) η).comp
        (evaluateFamily basis ε k hk coords) =
      evaluateFamily basis' ε' l hl (fun i ↦
        Algebra.TensorProduct.map (smoothPullback g hg) η (coords i)) := by
  apply evaluateFamily_unique
  simp

/-- Evaluating the pullback of a smooth operation along a Cartesian smooth map is evaluation
at the tuple of its realized component functions. -/
theorem evaluateFamily_comp_smoothPullback {m : ℕ} (g : E(n) → E(m)) (hg : ContDiff ℝ ∞ g) :
    (evaluateFamily basis ε k hk coords).comp (smoothPullback g hg) =
      evaluateFamily basis ε k hk (fun i ↦
        evaluateFamily basis ε k hk coords (smoothPullback g hg (increment (0 : E(m)) i))) := by
  apply evaluateFamily_unique
  intro i
  rfl

end Evaluation

end SyntheticDifferentialGeometry.Cahiers
