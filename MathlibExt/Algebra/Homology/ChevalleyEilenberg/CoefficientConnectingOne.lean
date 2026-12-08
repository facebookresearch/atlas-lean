/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologySequence
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneCycles
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality

/-!
# The actual degree-one CE coefficient connecting formula

Let `f : M → N` and `g : N → Q` be a short exact sequence of
compatible Lie coefficients. If `f a = [x,m]`, then `x ⊗ g m` is
an actual one-cycle. The native connecting map sends its native class
to minus the native H₀ class of `a`. The sign comes from the actual
exterior-first coefficient differential, which is minus the action
in degree one. Surjectivity and exactness of the coefficient sequence
earn suitable action preimages for every invariant pure-tensor class.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientSequence

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {M N Q : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]
variable (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ Q) (hfg : g.comp f = 0)
local notation "MC" => ModuleCat.{max u v w} R
local notation "U" => ModuleCat.of R (ULift.{max v w} R)
local notation "CM" => coefficientComplex R L M
local notation "CN" => coefficientComplex R L N
local notation "CQ" => coefficientComplex R L Q

private def representative (A : MC) (x : A) : U ⟶ A :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton R A x).comp
    (ULift.moduleEquiv : ULift.{max v w} R ≃ₗ[R] R).toLinearMap)

private theorem representative_apply (A : MC) (x : A) (r : ULift.{max v w} R) :
    representative R A x r = r.down • x := rfl

private theorem representative_one (A : MC) (x : A) :
    representative R A x (ULift.up 1) = x := by
  rw [representative_apply, one_smul]

private theorem representative_comp {A B : MC} (x : A) (φ : A ⟶ B) :
    representative R A x ≫ φ = representative R B (φ x) := by
  ext r
  change φ (r.down • x) = r.down • φ x
  exact φ.hom.map_smul r.down x

private theorem representative_zero (A : MC) : representative R A (0 : A) = 0 := by
  ext r
  change r.down • (0 : A) = 0
  exact smul_zero _

private theorem liftCycles_representative_one (K : ChainComplex MC ℕ)
    (i j : ℕ) (hj : (ComplexShape.down ℕ).next i = j)
    (x : K.X i) (hx : K.d i j x = 0) :
    K.iCycles i (K.liftCycles (representative R (K.X i) x) j hj
      (by rw [representative_comp, hx, representative_zero]) (ULift.up 1)) = x := by
  have h := congrArg (fun φ => φ (ULift.up 1 : ULift.{max v w} R))
    (K.liftCycles_i (representative R (K.X i) x) j hj
      (by rw [representative_comp, hx, representative_zero]))
  simpa only [representative_one] using h

/-- An action preimage in the first coefficient makes the actual quotient tensor a one-cycle. -/
theorem actionCycle_of_preimage (x : L) (m : N) (a : M) (ha : f a = ⁅x, m⁆) :
    ⁅x, g m⁆ = 0 := by
  rw [← g.map_lie, ← ha]
  exact congrArg (fun h => h a) hfg

variable (hS : (sourceShortComplex R L f g hfg).ShortExact)
variable (hT : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q ∨
  Nonempty ((sourceShortComplex R L f g hfg).Splitting))

/-- Native connecting sends an actual quotient generator cycle to minus its coefficient action-preimage class. -/
theorem connecting_classOf_preimage (x : L) (m : N) (a : M) (ha : f a = ⁅x, m⁆) :
    connecting R L f g hfg hS hT 0
      (CoefficientHomologyOne.classOf R L Q x (g m)
        (actionCycle_of_preimage R L f g hfg x m a ha)) =
          -CoefficientHomologyZero.classOf R L M a := by
  let q : CQ.X 1 := HomologyOne.generator R L x ⊗ₜ[R] g m
  let p : CN.X 1 := HomologyOne.generator R L x ⊗ₜ[R] m
  let z : CM.X 0 := (CoefficientHomologyZero.zeroEquiv R L M).symm (-a)
  have hq : CQ.d 1 0 q = 0 := by
    apply (CoefficientHomologyOne.differential_eq_zero_iff R L Q q).mpr
    simpa only [q, CoefficientHomologyOne.oneEquiv_generator_tmul,
      CoefficientHomologyOne.action, LieModule.toModuleHom_apply] using
        actionCycle_of_preimage R L f g hfg x m a ha
  have hp : (coefficientComplexMap R L N g).f 1 p = q :=
    coefficientComplexMap_f_tmul R L N g 1 (HomologyOne.generator R L x) m
  have hz : (coefficientComplexMap R L M f).f 0 z = CN.d 1 0 p := by
    apply (CoefficientHomologyZero.zeroEquiv R L N).injective
    have h := LinearMap.congr_fun (CoefficientHomologyZero.zeroEquiv_naturality R L f) z
    change CoefficientHomologyZero.zeroEquiv R L N
      ((coefficientComplexMap R L M f).f 0 z) =
        f (CoefficientHomologyZero.zeroEquiv R L M z) at h
    rw [h]
    change f (-a) = CoefficientHomologyZero.zeroEquiv R L N
      (CN.d 1 0 (HomologyOne.generator R L x ⊗ₜ[R] m))
    rw [map_neg, ha, coefficientComplex_d_succ, CoefficientHomologyZero.differential_action]
  have hδ := (earnedShortExact R L f g hfg hS hT).δ_eq 1 0 rfl
    (representative R (CQ.X 1) q) (by rw [representative_comp, hq, representative_zero])
    (representative R (CN.X 1) p) (by rw [representative_comp, hp])
    (representative R (CM.X 0) z) (by rw [representative_comp, representative_comp, hz])
    0 rfl
  have hδ₁ := congrArg (fun φ => φ (ULift.up 1 : ULift.{max v w} R)) hδ
  have hclassQ : CQ.homologyπ 1
      (CQ.liftCycles (representative R (CQ.X 1) q) 0 rfl
        (by rw [representative_comp, hq, representative_zero]) (ULift.up 1)) =
      CoefficientHomologyOne.classOf R L Q x (g m)
        (actionCycle_of_preimage R L f g hfg x m a ha) := by
    change CQ.homologyπ 1 _ = CQ.homologyπ 1
      (CoefficientHomologyOne.tensorToCycles R L Q
        (CoefficientHomologyOne.pureCycle R L Q x (g m) _))
    congr 1
    apply (ModuleCat.mono_iff_injective (CQ.iCycles 1)).mp inferInstance
    rw [liftCycles_representative_one R CQ 1 0 rfl q hq,
      CoefficientHomologyOne.iCycles_tensorToCycles]
    exact (CoefficientHomologyOne.oneEquiv_symm_tmul R L Q x (g m)).symm
  have hclassM : CM.homologyπ 0
      (CM.liftCycles (representative R (CM.X 0) z) 0 rfl
        (by
          rw [representative_comp, CoefficientHomologyZero.d_zero_zero]
          exact representative_zero R (CM.X 0)) (ULift.up 1)) =
            CoefficientHomologyZero.classOf R L M (-a) := by
    change CM.homologyπ 0 _ = CM.homologyπ 0
      ((CM.iCyclesIso 0 0 rfl (CoefficientHomologyZero.d_zero_zero R L M)).inv z)
    congr 1
    apply (ModuleCat.mono_iff_injective (CM.iCycles 0)).mp inferInstance
    rw [liftCycles_representative_one R CM 0 0 rfl z
      (by rw [CoefficientHomologyZero.d_zero_zero]; rfl)]
    let e₀ := (CM.iCyclesIso 0 0 rfl (CoefficientHomologyZero.d_zero_zero R L M)).toLinearEquiv
    exact (e₀.apply_symm_apply z).symm
  change connecting R L f g hfg hS hT 0
    (CQ.homologyπ 1 (CQ.liftCycles (representative R (CQ.X 1) q) 0 rfl
      (by rw [representative_comp, hq, representative_zero]) (ULift.up 1))) =
        CM.homologyπ 0 (CM.liftCycles (representative R (CM.X 0) z) 0 rfl
          (by
            rw [representative_comp, CoefficientHomologyZero.d_zero_zero]
            exact representative_zero R (CM.X 0)) (ULift.up 1)) at hδ₁
  rw [hclassQ, hclassM] at hδ₁
  simpa only [map_neg] using hδ₁

/-- Every invariant quotient coefficient has an actual middle lift and a first-coefficient action preimage. -/
theorem exists_action_preimage (x : L) (q : Q) (hq : ⁅x, q⁆ = 0) :
    ∃ m : N, ∃ a : M, g m = q ∧ f a = ⁅x, m⁆ := by
  obtain ⟨m, hm⟩ := hS.moduleCat_surjective_g q
  have hgm : g ⁅x, m⁆ = 0 := by rw [g.map_lie, hm, hq]
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (sourceShortComplex R L f g hfg)).mp hS.exact
  obtain ⟨a, ha⟩ := (he ⁅x, m⁆).mp hgm
  exact ⟨m, a, hm, ha⟩

end ChevalleyEilenberg.CoefficientSequence
