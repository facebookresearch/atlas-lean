/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.SemilinearShiftCoherence
public import Mathlib.Algebra.Regular.SMul

/-!
# Original scalar obstructions under semilinear Roos transport

For $\sigma:R\to S$ and an actual semilinear coefficient map $f$, the
native common-carrier Roos transport is $R$-linear into the restricted
$S$-cokernel. It sends the original lifted class of $rm$ to the actual
lifted $S$-class of $\sigma(r)f(m)$.

The transported class is zero exactly when that original target
coefficient is zero. Thus the scalar obstruction is precise even when
$\sigma$ or $f$ is not injective. If $f$ is injective and $r$ is regular
on the original module, a nonzero coefficient gives a nonzero transported
scalar class. No regularity of the full Roos cokernel is inferred.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe uR uS uT v w z

namespace CochainComplex.NegativeCyclic

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
variable (σ : R →+* S) (ρ : S →+* T)
variable {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module S N]
  {P : Type z} [AddCommGroup P] [Module T P]

local notation "AM" => moduleDirectSumShiftTower R M ⋙
  ModuleCat.uliftFunctor.{max v w z, v} R
local notation "BN" => moduleDirectSumShiftTower S N ⋙
  ModuleCat.uliftFunctor.{max v w z, w} S
local notation "F" => ModuleCat.restrictScalars σ

/-- **Original source scalar law on the actual lifted coefficient class.**

For $r\in R$ and $m\in M$, the actual lifted original class satisfies
$r r_m^H=r_{rm}^H$. This is the native linearity of the original
product coefficient map followed by the original cokernel projection.

Source: derived here. -/
theorem semilinearShiftSourceClass_smul (r : R) (m : M) :
    r • (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m) =
      (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R (r • m)) := by
  let c : M →ₗ[R] sequentialLimOne AM :=
    (sequentialLimOneπ AM).hom.comp
      (show M →ₗ[R] sequentialProduct AM from moduleDirectSumShiftLiftedProductLinear R)
  exact (map_smul c r m).symm

/-- **Actual target scalar readout of the native semilinear Roos map.**

The original transport sends $r r_m^H$ to
$\sigma(r)r_{f(m)}^H$, in the actual restricted target module.
The scalar change is the native restriction action, not a supplied
semilinear transport law.

Source: derived here. -/
theorem semilinearShiftRoosClass_scalar_readout (f : M →ₛₗ[σ] N) (r : R) (m : M) :
    semilinearShiftRoosMap σ f
        (r • (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m)) =
      (show F.obj (sequentialLimOne BN) from
        σ r • (show sequentialLimOne BN from moduleDirectSumShiftLiftedRoosClass S (f m))) := by
  rw [map_smul, semilinearShiftRoosClass_map]
  exact ModuleCat.restrictScalars.smul_def σ r _

/-- **Exact original coefficient criterion for a transported scalar class.**

The actual transported scalar class is zero precisely when
$\sigma(r)f(m)=0$ in the original target coefficient module. This
criterion retains the original scalar and the same semilinear map.

Source: derived here. -/
theorem semilinearShiftRoosClass_scalar_eq_zero_iff (f : M →ₛₗ[σ] N) (r : R) (m : M) :
    semilinearShiftRoosMap σ f
        (r • (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m)) = 0 ↔
      σ r • f m = 0 := by
  rw [semilinearShiftSourceClass_smul, semilinearShiftRoosClass_map_eq_zero_iff,
    f.map_smulₛₗ]

/-- **A killed original scalar coefficient gives an actual killed Roos class.**

If the actual target coefficient satisfies $\sigma(r)f(m)=0$, the
native semilinear Roos transport kills the original scalar class.
This holds without injectivity of the ring or coefficient map.

Source: derived here. -/
theorem semilinearShiftRoosClass_scalar_zero (f : M →ₛₗ[σ] N) (r : R) (m : M)
    (h : σ r • f m = 0) :
    semilinearShiftRoosMap σ f
      (r • (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m)) = 0 :=
  (semilinearShiftRoosClass_scalar_eq_zero_iff σ f r m).2 h

/-- **Injective semilinear coefficients retain regular-scalar nonvanishing.**

If $f$ is injective, $r$ acts injectively on the original module, and
$m\ne0$, then the actual transported scalar class is nonzero.
The proof recovers the original coefficient from the exact zero criterion.

Source: derived here. -/
theorem semilinearShiftRoosClass_scalar_ne_zero_of_regular
    (f : M →ₛₗ[σ] N) (hf : Function.Injective f) (r : R)
    (hr : IsSMulRegular M r) (m : M) (hm : m ≠ 0) :
    semilinearShiftRoosMap σ f
      (r • (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m)) ≠ 0 := by
  intro h
  have hc := (semilinearShiftRoosClass_scalar_eq_zero_iff σ f r m).1 h
  have hcoeff : r • m = 0 := hf (by rw [f.map_smulₛₗ, hc, map_zero])
  exact hm (hr (hcoeff.trans (smul_zero r).symm))

/-- **An actual nonzero image coefficient gives nonzero Roos transport.**

If $f(m)\ne0$, the actual native transport of the original coefficient
class is nonzero. This uses the exact native transported-class zero
criterion, with no assumed nonzero class as input.

Source: derived here. -/
theorem semilinearShiftRoosClass_map_ne_zero (f : M →ₛₗ[σ] N) (m : M) (hm : f m ≠ 0) :
    semilinearShiftRoosMap σ f
      (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m) ≠ 0 := by
  intro h
  exact hm ((semilinearShiftRoosClass_map_eq_zero_iff σ f m).1 h)

end CochainComplex.NegativeCyclic
