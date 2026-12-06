/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFirstOrderBodyOffsetComposition

/-!
# Inverting first-order Cartesian maps over a smooth inverse

For square-zero coefficient augmentation ideals, the restriction of a formal pullback to the
augmentation ideal depends only on its body. Over a smooth inverse body, the inverse offsets
are the negative of the original offsets transported and acted on by the inverse derivative.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {b m : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W]
variable (α : W →ₐ[ℝ] ℝ) (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)
local notation "K(" d ")" => RingHom.ker (AlgHom.toRingHom (familyAugmentation α d))

private local instance tensorCommRing (d : ℕ) : CommRing F(d, W) :=
  Algebra.TensorProduct.instCommRing

variable {g : E(b) → E(m)} {h : E(m) → E(b)}
variable (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)

private theorem aug_tmul {d : ℕ} (f : S(d)) (w : W) :
    familyAugmentation α d (f ⊗ₜ[ℝ] w) = α w • f := by
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  exact mul_comm _ _

private theorem eval_smoothTensor {d c : ℕ} {p : E(d) → E(c)} (hp : ContDiff ℝ ∞ p)
    (x : E(d)) (z : F(c, W)) :
    S(d).tensorEval W x (Algebra.TensorProduct.map (smoothPullback p hp) (AlgHom.id ℝ W) z) =
      S(c).tensorEval W (p x) z := by
  exact AlgHom.congr_fun
    (S(c).tensorEval_comp_map (smoothPullback p hp) (AlgHom.id ℝ W)
      (fun f ↦ smoothPullback_apply p hp f x)) z

include hα in
/-- On the augmentation ideal, evaluation of a first-order formal pullback is ordinary
pullback of the coefficient-valued tensor along the smooth body. -/
theorem tensorEval_bodyFiber_ker (φ : CoefficientFixedBodyFiber α g hg)
    (x : E(b)) (z : K(m)) :
    S(b).tensorEval W x (φ.val.val z.val) = S(m).tensorEval W (g x) z.val := by
  let q := (S(b).tensorEval W x).comp φ.val.val
  let p := S(m).tensorEval W (g x)
  let ins : S(m) →ₐ[ℝ] F(m, W) := Algebra.TensorProduct.includeLeft
  have hscalar (t : F(m, W)) : α (q t) = α (p t) := by
    change α (S(b).tensorEval W x (φ.val.val t)) = α (S(m).tensorEval W (g x) t)
    rw [← familyAugmentation_apply, ← familyAugmentation_apply]
    have ht := AlgHom.congr_fun φ.property t
    simp only [AlgHom.comp_apply] at ht
    rw [ht, smoothPullback_apply]
  have hpure (f : S(m)) (w : W) (r : F(m, W) →ₐ[ℝ] W)
      (hr : r ((1 : S(m)) ⊗ₜ[ℝ] w) = w) :
      r (f ⊗ₜ[ℝ] w) = r (ins f) * w := by
    rw [show f ⊗ₜ[ℝ] w = (f ⊗ₜ[ℝ] (1 : W)) * ((1 : S(m)) ⊗ₜ[ℝ] w) by
      simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, hr]
    rfl
  have hdiff (t : F(m, W)) : q t - p t =
      q (ins (familyAugmentation α m t)) - p (ins (familyAugmentation α m t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul f w =>
      have hq : q ((1 : S(m)) ⊗ₜ[ℝ] w) = w := by
        change S(b).tensorEval W x (φ.val.val ((1 : S(m)) ⊗ₜ[ℝ] w)) = w
        rw [show φ.val.val ((1 : S(m)) ⊗ₜ[ℝ] w) = (1 : S(b)) ⊗ₜ[ℝ] w from
          AlgHom.congr_fun φ.val.property w]
        simp
      have hp : p ((1 : S(m)) ⊗ₜ[ℝ] w) = w := by simp [p]
      rw [hpure f w q hq, hpure f w p hp, ← sub_mul, aug_tmul, map_smul, map_smul,
        map_smul, ← smul_sub, Algebra.smul_def, mul_comm (algebraMap ℝ W (α w))]
      have ha : q (ins f) - p (ins f) ∈ RingHom.ker α.toRingHom := by
        change α (_ - _) = 0
        rw [map_sub, hscalar, sub_self]
      have hw : w - algebraMap ℝ W (α w) ∈ RingHom.ker α.toRingHom := by
        change α (_ - _) = 0
        simp
      have hm := Ideal.mul_mem_mul ha hw
      rw [← pow_two, hα, Ideal.mem_bot] at hm
      rwa [mul_sub, sub_eq_zero] at hm
    | add s t hs ht =>
      simp only [map_add]
      rw [add_sub_add_comm, hs, ht, ← add_sub_add_comm]
  have hz : familyAugmentation α m z.val = 0 := z.property
  have hd := hdiff z.val
  rw [hz, map_zero, map_zero, map_zero, sub_zero] at hd
  exact sub_eq_zero.mp hd

variable (basis : Module.Basis ι ℝ W)

include hα basis in
/-- On the tensor augmentation ideal, a square-zero formal pullback agrees with the native
coefficient-preserving tensor map of its smooth body. -/
theorem bodyFiber_apply_ker (φ : CoefficientFixedBodyFiber α g hg) (z : K(m)) :
    φ.val.val z.val = Algebra.TensorProduct.map (smoothPullback g hg) (AlgHom.id ℝ W) z.val := by
  apply S(b).tensorEval_ext basis
  intro x
  rw [tensorEval_bodyFiber_ker α hα hg φ, eval_smoothTensor hg]

variable [Finite ι]

/-- The inverse offset is the negative original offset acted on by the inverse body's derivative
and pulled back along the inverse body. It is still in the tensor augmentation ideal. -/
def firstOrderInverseOffset (φ : CoefficientFixedBodyFiber α g hg) (i : Fin b) : K(m) := by
  let t := coefficientFixedBodyFiberEquiv α g hg basis 1 hα φ
  let v : F(b, W) := ∑ j : Fin m, (bodyJacobianEntry hg hh i j ⊗ₜ[ℝ] (1 : W)) * (t j).val
  refine ⟨Algebra.TensorProduct.map (smoothPullback h hh) (AlgHom.id ℝ W) (-v), ?_⟩
  change familyAugmentation α m _ = 0
  apply Subtype.ext
  funext y
  rw [familyAugmentation_apply, eval_smoothTensor hh, ← familyAugmentation_apply, map_neg]
  have hv : familyAugmentation α b v = 0 := by
    simp only [v, map_sum, map_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [show familyAugmentation α b (t j).val = 0 from (t j).property, mul_zero]
  rw [hv, neg_zero]
  rfl

/-- The inverse offset is transported by the native smooth pullback tensored with the identity. -/
theorem firstOrderInverseOffset_val (φ : CoefficientFixedBodyFiber α g hg) (i : Fin b) :
    (firstOrderInverseOffset α hα hg hh basis φ i).val =
      Algebra.TensorProduct.map (smoothPullback h hh) (AlgHom.id ℝ W)
        (-(∑ j : Fin m, (bodyJacobianEntry hg hh i j ⊗ₜ[ℝ] (1 : W)) *
          (coefficientFixedBodyFiberEquiv α g hg basis 1 hα φ j).val)) := by rfl

/-- Extended Taylor evaluation of the corrected inverse offsets over the smooth inverse body. -/
def firstOrderInverseOverBody (φ : CoefficientFixedBodyFiber α g hg) :
    CoefficientFixedBodyFiber α h hh :=
  (coefficientFixedBodyFiberEquiv α h hh basis 1 hα).symm
    (firstOrderInverseOffset α hα hg hh basis φ)

/-- The candidate's literal offsets are those obtained by the inverse derivative and transport. -/
@[simp]
theorem firstOrderInverseOverBody_offset (φ : CoefficientFixedBodyFiber α g hg) :
    coefficientFixedBodyFiberEquiv α h hh basis 1 hα
        (firstOrderInverseOverBody α hα hg hh basis φ) =
      firstOrderInverseOffset α hα hg hh basis φ := by
  exact Equiv.apply_symm_apply _ _

/-- The constructed map is a right inverse whenever the body equations give `h ∘ g = id`. -/
theorem comp_firstOrderInverseOverBody (φ : CoefficientFixedBodyFiber α g hg)
    (hleft : Function.LeftInverse h g) :
    φ.val.val.comp (firstOrderInverseOverBody α hα hg hh basis φ).val.val =
      AlgHom.id ℝ F(b, W) := by
  let ψ := firstOrderInverseOverBody α hα hg hh basis φ
  let χ := coefficientFixedBodyFiberComp α hg hh φ ψ
  have hχ : χ.val = (⟨AlgHom.id ℝ F(b, W), AlgHom.id_comp _⟩ : CoefficientFixedMap b b W) := by
    apply (coefficientFixedCoordinateEquiv basis α 1 hα).injective
    funext i
    rw [coefficientFixedCoordinateEquiv_id, coefficientFixedCoordinateEquiv_apply]
    have h0 : (coefficientFixedBodyFiberEquiv α (h ∘ g) (hh.comp hg) basis 1 hα χ i).val =
        0 := by
      apply S(b).tensorEval_ext basis
      intro x
      rw [tensorEval_coefficientFixedBodyFiberComp_orderOne α basis hα hg hh φ ψ, map_zero]
      have ht : coefficientFixedBodyFiberEquiv α h hh basis 1 hα ψ =
          firstOrderInverseOffset α hα hg hh basis φ :=
        firstOrderInverseOverBody_offset _ _ _ _ _ _
      rw [ht, tensorEval_bodyFiber_ker α hα hg φ, firstOrderInverseOffset_val,
        eval_smoothTensor hh, hleft x]
      simp only [map_neg, map_sum, map_mul, Subalgebra.tensorEval_tmul, bodyJacobianEntry_apply,
        Algebra.smul_def, mul_one, add_neg_cancel]
    rw [coefficientFixedBodyFiberEquiv_apply_val] at h0
    rw [sub_eq_zero.mp h0]
    congr 1
    apply Subtype.ext
    funext x
    rw [smoothPullback_apply, Function.comp_apply, hleft x]
  rw [← coefficientFixedBodyFiberComp_val α hg hh φ ψ]
  exact congrArg Subtype.val hχ

/-- The other composite is also the identity for a two-sided smooth inverse of the body. -/
theorem firstOrderInverseOverBody_comp (φ : CoefficientFixedBodyFiber α g hg)
    (hleft : Function.LeftInverse h g) (hright : Function.RightInverse h g) :
    (firstOrderInverseOverBody α hα hg hh basis φ).val.val.comp φ.val.val =
      AlgHom.id ℝ F(m, W) := by
  let ψ := firstOrderInverseOverBody α hα hg hh basis φ
  let τ := firstOrderInverseOverBody α hα hh hg basis ψ
  have hφ : φ.val.val.comp ψ.val.val = AlgHom.id ℝ F(b, W) :=
    comp_firstOrderInverseOverBody α hα hg hh basis φ hleft
  have hψ : ψ.val.val.comp τ.val.val = AlgHom.id ℝ F(m, W) :=
    comp_firstOrderInverseOverBody α hα hh hg basis ψ hright
  have he : φ.val.val = τ.val.val := by
    calc
      φ.val.val = φ.val.val.comp (ψ.val.val.comp τ.val.val) := by rw [hψ, AlgHom.comp_id]
      _ = τ.val.val := by rw [← AlgHom.comp_assoc, hφ, AlgHom.id_comp]
  change ψ.val.val.comp φ.val.val = _
  rwa [he]

/-- The original coefficient-fixed map and its constructed first-order inverse form a native
real algebra equivalence. -/
def firstOrderEquivOverBody (φ : CoefficientFixedBodyFiber α g hg)
    (hleft : Function.LeftInverse h g) (hright : Function.RightInverse h g) :
    F(m, W) ≃ₐ[ℝ] F(b, W) :=
  AlgEquiv.ofAlgHom φ.val.val (firstOrderInverseOverBody α hα hg hh basis φ).val.val
    (comp_firstOrderInverseOverBody α hα hg hh basis φ hleft)
    (firstOrderInverseOverBody_comp α hα hg hh basis φ hleft hright)

private theorem body_leftInverse_of_comp (φ : CoefficientFixedBodyFiber α g hg)
    (ψ : CoefficientFixedBodyFiber α h hh)
    (hc : φ.val.val.comp ψ.val.val = AlgHom.id ℝ F(b, W)) : Function.LeftInverse h g := by
  intro x
  apply WithLp.ofLp_injective 2
  funext i
  have hs := (coefficientFixedBodyFiberComp α hg hh φ ψ).property
  rw [coefficientFixedBodyFiberComp_val, hc, AlgHom.comp_id] at hs
  have hi := congrArg (fun f : S(b) ↦ f.val x)
    (AlgHom.congr_fun hs (increment (0 : E(b)) i ⊗ₜ[ℝ] (1 : W)))
  simp only [AlgHom.comp_apply, smoothPullback_apply, aug_tmul, map_one, one_smul] at hi
  change (x - 0) i = (h (g x) - 0) i at hi
  simpa only [sub_zero] using hi.symm

/-- A coefficient-fixed native algebra equivalence has mutually inverse extracted smooth
bodies. The inverse algebra equivalence fixes the same coefficient inclusions. -/
theorem familyBody_inverse_of_coefficientFixedEquiv (e : F(m, W) ≃ₐ[ℝ] F(b, W))
    (he : e.toAlgHom.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight) :
    ∃ he' : e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight =
        Algebra.TensorProduct.includeRight,
      let g := familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα ⟨e.toAlgHom, he⟩)
      let h := familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα ⟨e.symm.toAlgHom, he'⟩)
      Function.LeftInverse h g ∧ Function.RightInverse h g := by
  have he' : e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
    apply AlgHom.ext
    intro w
    apply e.injective
    change e (e.symm (Algebra.TensorProduct.includeRight w)) =
      e (Algebra.TensorProduct.includeRight w)
    rw [e.apply_symm_apply]
    exact (AlgHom.congr_fun he w).symm
  let φ : CoefficientFixedMap m b W := ⟨e.toAlgHom, he⟩
  let ψ : CoefficientFixedMap b m W := ⟨e.symm.toAlgHom, he'⟩
  let g := familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα φ)
  let h := familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα ψ)
  let Φ : CoefficientFixedBodyFiber α g (contDiff_familyBody _ _) :=
    ⟨φ, familyAugmentation_comp_coefficientFixedMap α basis 1 hα φ⟩
  let Ψ : CoefficientFixedBodyFiber α h (contDiff_familyBody _ _) :=
    ⟨ψ, familyAugmentation_comp_coefficientFixedMap α basis 1 hα ψ⟩
  refine ⟨he', body_leftInverse_of_comp α _ _ Φ Ψ ?_, body_leftInverse_of_comp α _ _ Ψ Φ ?_⟩
  · exact AlgHom.ext e.apply_symm_apply
  · exact AlgHom.ext e.symm_apply_apply

end SyntheticDifferentialGeometry.Cahiers
