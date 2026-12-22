/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# State vectors for nonunital GNS representations

Let `A` be a possibly nonunital complex C-star algebra with a star-compatible order,
and let `f : A →ₚ[ℂ] ℂ` be a positive functional whose associated continuous linear map
has operator norm one.

The coefficient map on `f.PreGNS` extends continuously to the existing completion `f.GNS`.
Its Riesz representing vector has norm one, pairs with the embedded element `a` by `f(a)`,
and is sent to that embedded element by the GNS representation of `a`. Its representation
orbit is dense in `f.GNS`.

The construction uses the GNS seminorm, completion and representation already attached
to `f`. The coefficient algebra need not be unital or separable.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace

namespace PositiveLinearMap

universe uA

variable {A : Type uA} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (f : A →ₚ[ℂ] ℂ)
variable (hf : ‖((PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) : A →L[ℂ] ℂ)‖ = 1)

include hf

/-- A norm-one positive functional is bounded by its GNS seminorm. -/
theorem gnsStateCoefficient_bound (x : f.PreGNS) :
    ‖f (f.ofPreGNS x)‖ ≤ ‖x‖ := by
  have h := PositiveContinuousLinearMap.norm_map_le_sqrt_opNorm_mul
    (PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) (f.ofPreGNS x)
  change ‖f (f.ofPreGNS x)‖ ≤
    √‖((PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) : A →L[ℂ] ℂ)‖ *
      √‖f (star (f.ofPreGNS x) * f.ofPreGNS x)‖ at h
  rw [hf, Real.sqrt_one, one_mul] at h
  rw [preGNS_norm_def']
  exact h

/-- The continuous coefficient functional on the seminormed PreGNS space. -/
def gnsStateFunctionalPre : f.PreGNS →L[ℂ] ℂ :=
  ((LinearMap.ofClass f).comp f.ofPreGNS.toLinearMap).mkContinuous 1 fun x => by
    simpa only [one_mul, LinearMap.comp_apply, LinearMap.coe_ofClass,
      LinearEquiv.coe_toLinearMap] using f.gnsStateCoefficient_bound hf x

/-- The coefficient functional evaluates to `f` on every PreGNS vector. -/
theorem gnsStateFunctionalPre_apply (x : f.PreGNS) :
    f.gnsStateFunctionalPre hf x = f (f.ofPreGNS x) := rfl

/-- The coefficient functional extended continuously to the GNS completion. -/
def gnsStateFunctional : f.GNS →L[ℂ] ℂ :=
  (f.gnsStateFunctionalPre hf).fromCompletion

/-- The extension agrees with the coefficient functional on embedded PreGNS vectors. -/
theorem gnsStateFunctional_apply_coe (x : f.PreGNS) :
    f.gnsStateFunctional hf (x : f.GNS) = f (f.ofPreGNS x) := by
  rw [gnsStateFunctional, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- The extended coefficient functional is contractive. -/
theorem gnsStateFunctional_bound (x : f.GNS) :
    ‖f.gnsStateFunctional hf x‖ ≤ ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (f.gnsStateFunctional hf).continuous.norm continuous_norm
  | ih x =>
      simpa only [gnsStateFunctional_apply_coe, UniformSpace.Completion.norm_coe] using
        f.gnsStateCoefficient_bound hf x

/-- The extended coefficient functional has operator norm at most one. -/
theorem gnsStateFunctional_norm_le : ‖f.gnsStateFunctional hf‖ ≤ 1 := by
  refine (f.gnsStateFunctional hf).opNorm_le_bound (M := (1 : ℝ)) zero_le_one ?_
  intro x
  simpa only [one_mul] using f.gnsStateFunctional_bound hf x

/-- The Riesz representing vector of the coefficient functional on `f.GNS`. -/
def gnsStateVector : f.GNS :=
  (InnerProductSpace.toDual ℂ f.GNS).symm (f.gnsStateFunctional hf)

/-- Pairing with the state vector computes the extended coefficient functional. -/
theorem gnsStateVector_inner (x : f.GNS) :
    ⟪f.gnsStateVector hf, x⟫_ℂ = f.gnsStateFunctional hf x := by
  exact InnerProductSpace.toDual_symm_apply

/-- Pairing the state vector with an embedded coefficient element gives `f(a)`. -/
theorem gnsStateVector_inner_coe (a : A) :
    ⟪f.gnsStateVector hf, (f.toPreGNS a : f.GNS)⟫_ℂ = f a := by
  rw [gnsStateVector_inner, gnsStateFunctional_apply_coe, ofPreGNS_toPreGNS]

/-- Pairings with embedded coefficient elements determine the state vector uniquely. -/
theorem gnsStateVector_unique (y : f.GNS)
    (hy : ∀ a : A, f a = ⟪y, (f.toPreGNS a : f.GNS)⟫_ℂ) :
    y = f.gnsStateVector hf := by
  apply ext_inner_right ℂ
  intro z
  have heq : (fun x : f.GNS => ⟪y, x⟫_ℂ) =
      (fun x : f.GNS => ⟪f.gnsStateVector hf, x⟫_ℂ) :=
    Continuous.ext_on
      (UniformSpace.Completion.denseRange_coe : DenseRange fun x : f.PreGNS => (x : f.GNS))
      (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      (by
        rintro x ⟨b, rfl⟩
        simpa only [toPreGNS_ofPreGNS] using
          (hy (f.ofPreGNS b)).symm.trans
            (f.gnsStateVector_inner_coe hf (f.ofPreGNS b)).symm)
  exact congrFun heq z

/-- The state vector has norm at most one. -/
theorem gnsStateVector_norm_le : ‖f.gnsStateVector hf‖ ≤ 1 := by
  calc
    ‖f.gnsStateVector hf‖ = ‖f.gnsStateFunctional hf‖ :=
      (InnerProductSpace.toDual ℂ f.GNS).symm.norm_map (f.gnsStateFunctional hf)
    _ ≤ 1 := f.gnsStateFunctional_norm_le hf

/-- The GNS embedding is contractive for a norm-one positive functional. -/
theorem gnsStateEmbedding_norm_le (a : A) :
    ‖(f.toPreGNS a : f.GNS)‖ ≤ ‖a‖ := by
  rw [UniformSpace.Completion.norm_coe]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg a)).mp
  rw [preGNS_norm_def', ofPreGNS_toPreGNS, Real.sq_sqrt (norm_nonneg _)]
  have h := ((PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) : A →L[ℂ] ℂ).le_opNorm (star a * a)
  change ‖f (star a * a)‖ ≤
    ‖((PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) : A →L[ℂ] ℂ)‖ * ‖star a * a‖ at h
  simpa only [hf, one_mul, CStarRing.norm_star_mul_self, pow_two] using h

/-- The state vector of a norm-one positive functional has norm one. -/
theorem gnsStateVector_norm : ‖f.gnsStateVector hf‖ = 1 := by
  have hnorm : ‖((PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) : A →L[ℂ] ℂ)‖ ≤
      ‖f.gnsStateVector hf‖ := by
    refine (((PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) :
      A →L[ℂ] ℂ)).opNorm_le_bound (M := ‖f.gnsStateVector hf‖)
        (norm_nonneg (f.gnsStateVector hf)) ?_
    intro a
    change ‖f a‖ ≤ ‖f.gnsStateVector hf‖ * ‖a‖
    rw [← gnsStateVector_inner_coe f hf a]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (f.gnsStateEmbedding_norm_le hf a) (norm_nonneg _))
  apply le_antisymm (f.gnsStateVector_norm_le hf)
  simpa only [hf] using hnorm

/-- The GNS representation sends the state vector to the embedded coefficient element. -/
theorem gnsStateVector_action (a : A) :
    f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf) = (f.toPreGNS a : f.GNS) := by
  apply ext_inner_right ℂ
  intro y
  have heq :
      (fun z : f.GNS => ⟪f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf), z⟫_ℂ) =
        (fun z : f.GNS => ⟪(f.toPreGNS a : f.GNS), z⟫_ℂ) :=
    Continuous.ext_on
      (UniformSpace.Completion.denseRange_coe : DenseRange fun z : f.PreGNS => (z : f.GNS))
      (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      (by
        rintro z ⟨b, rfl⟩
        have hstar : f.gnsNonUnitalStarAlgHom a =
            ContinuousLinearMap.adjoint (f.gnsNonUnitalStarAlgHom (star a)) := by
          simpa only [star_star, ContinuousLinearMap.star_eq_adjoint] using
            map_star f.gnsNonUnitalStarAlgHom (star a)
        calc
          ⟪f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf), (b : f.GNS)⟫_ℂ =
              ⟪f.gnsStateVector hf, f.gnsNonUnitalStarAlgHom (star a) (b : f.GNS)⟫_ℂ :=
            (ContinuousLinearMap.eq_adjoint_iff _ _).mp hstar _ _
          _ = f.gnsStateFunctional hf (f.gnsNonUnitalStarAlgHom (star a) (b : f.GNS)) :=
            f.gnsStateVector_inner hf _
          _ = f (star a * f.ofPreGNS b) := by
            rw [gnsNonUnitalStarAlgHom_apply_coe, gnsStateFunctional_apply_coe,
              leftMulMapPreGNS_apply, ofPreGNS_toPreGNS]
          _ = ⟪(f.toPreGNS a : f.GNS), (b : f.GNS)⟫_ℂ := by
            rw [UniformSpace.Completion.inner_coe, preGNS_inner_def, ofPreGNS_toPreGNS])
  exact congrFun heq y

/-- The GNS representation and state vector realize `f` as a vector state. -/
theorem gnsStateVector_realizes (a : A) :
    f a = ⟪f.gnsStateVector hf, f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf)⟫_ℂ := by
  rw [gnsStateVector_action, gnsStateVector_inner_coe]

/-- The representation orbit of the state vector is dense in the GNS completion. -/
theorem gnsStateVector_dense_orbit :
    DenseRange fun a : A => f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf) := by
  have hset : (Set.range fun a : A => (f.toPreGNS a : f.GNS)) =
      Set.range fun b : f.PreGNS => (b : f.GNS) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f.toPreGNS a, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨f.ofPreGNS b, ?_⟩
      change (f.toPreGNS (f.ofPreGNS b) : f.GNS) = (b : f.GNS)
      rw [toPreGNS_ofPreGNS]
  have hd : DenseRange fun a : A => (f.toPreGNS a : f.GNS) := by
    change Dense (Set.range fun a : A => (f.toPreGNS a : f.GNS))
    rw [hset]
    exact UniformSpace.Completion.denseRange_coe
  simpa only [gnsStateVector_action] using hd

/-- The state vector has dense complex-linear representation orbit span. -/
theorem gnsStateVector_cyclic :
    (Submodule.span ℂ (Set.range fun a : A =>
      f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf))).topologicalClosure = ⊤ := by
  have horbit : Dense (Set.range fun a : A =>
      f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf)) :=
    f.gnsStateVector_dense_orbit hf
  have hd : Dense (Submodule.span ℂ (Set.range fun a : A =>
      f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf)) : Set f.GNS) :=
    horbit.mono Submodule.subset_span
  apply SetLike.coe_injective
  change closure (Submodule.span ℂ (Set.range fun a : A =>
    f.gnsNonUnitalStarAlgHom a (f.gnsStateVector hf)) : Set f.GNS) = Set.univ
  exact hd.closure_eq

end PositiveLinearMap
