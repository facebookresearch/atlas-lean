/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.SemilinearShiftRows
public import MathlibExt.Algebra.Homology.NegativeCyclic.RestrictionScalarsRoos

/-!
# Actual common-carrier semilinear shift-tower and Roos transport

Let $\sigma:R\to S$ be a ring homomorphism and $f:M\to_\sigma N$
a semilinear coefficient map. In a fixed common carrier universe, lift
both original shift towers natively and restrict the $S$-tower along
$\sigma$. The canonical down-readout of $f$ gives an actual native
morphism between these towers in the same $R$-module category.

Its original product map sends the lifted constant coefficient vector
of $m$ to the restricted lifted vector of $f(m)$. The native Roos map,
followed by the earned restriction comparison, therefore carries the
actual lifted class of $m$ to the actual lifted $S$-class of $f(m)$.
No expected comparison, Mittag--Leffler condition, or limit epimorphism
is input data.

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
local notation "BR" => BN ⋙ F

/-- **Actual lifted original semilinear coefficient row.**

The original row map in the fixed common carrier sends $x$ to
$\operatorname{up}(f_*(\operatorname{down}x))$. It is semilinear over
$\sigma$ and preserves the original finitely supported coefficients.

Source: derived here. -/
def semilinearShiftLiftedRow (f : M →ₛₗ[σ] N) :
    AM.obj (op 0) →ₛₗ[σ] BN.obj (op 0) :=
  ULift.moduleEquiv.symm.toLinearMap.comp
    ((semilinearShiftRows σ f).comp ULift.moduleEquiv.toLinearMap)

/-- **Original down-readout of the actual lifted semilinear row.**

The actual lifted row evaluates down to the same original coefficient
map $f_*$ on the original finitely supported vector.

Source: derived here. -/
theorem semilinearShiftLiftedRow_down (f : M →ₛₗ[σ] N)
    (x : ULift.{max v w z, v} (ℕ →₀ M)) :
    (semilinearShiftLiftedRow σ f x).down = semilinearShiftRows σ f x.down := rfl

/-- **Native restricted linear row of the original semilinear map.**

Mathlib's native semilinear-map equivalence turns the lifted row into
an actual $R$-linear morphism to the restricted lifted $S$-module.
It retains the same original down/up readout.

Source: derived here. -/
def semilinearShiftRestrictedRow (f : M →ₛₗ[σ] N) : AM.obj (op 0) ⟶ BR.obj (op 0) :=
  ModuleCat.semilinearMapAddEquiv σ (AM.obj (op 0)) (BN.obj (op 0))
    (semilinearShiftLiftedRow σ f)

/-- **Actual original semilinear inverse-tower morphism.**

The original lifted row maps form a native tower morphism from the
$R$-tower to the lifted $S$-tower restricted along $\sigma$.
Its successor naturality is the original shift-commutation equation.

Source: derived here. -/
def semilinearShiftTowerMap (f : M →ₛₗ[σ] N) : AM ⟶ BR :=
  NatTrans.ofOpSequence (fun _ => semilinearShiftRestrictedRow σ f)
    (fun i => by
      rw [Functor.comp_map, Functor.comp_map, Functor.comp_map,
        moduleDirectSumShiftTower_bond, moduleDirectSumShiftTower_bond]
      ext x
      change ULift.up (semilinearShiftRows σ f (moduleDirectSumShift R M x.down)) =
        ULift.up (moduleDirectSumShift S N (semilinearShiftRows σ f x.down))
      congr 1
      exact semilinearShiftRows_shift σ f x.down)

/-- **Actual native Roos transport of the original semilinear coefficient map.**

The native Roos map of the actual tower morphism is followed by the
earned restriction comparison. Its target is the original $S$-tower
Roos cokernel viewed through native restriction of scalars.

Source: derived here. -/
def semilinearShiftRoosMap (f : M →ₛₗ[σ] N) :
    sequentialLimOne AM ⟶ F.obj (sequentialLimOne BN) :=
  sequentialLimOneMap (semilinearShiftTowerMap σ f) ≫
    (restrictionSequentialLimOneIso σ BN).hom

/-- **Actual original target coefficient vector in the restricted product.**

The target vector is the original lifted $S$-product representative,
carried through the native restriction product comparison. Its original
row down-readout is still the same coefficient vector $ne_0$.

Source: derived here. -/
def semilinearShiftRestrictedProductElement (n : N) : sequentialProduct BR :=
  (restrictionSequentialProductIso σ BN).hom
    (show F.obj (sequentialProduct BN) from
      (show sequentialProduct BN from moduleDirectSumShiftLiftedProductLinear S n))

/-- **Original row down-readout of the restricted target coefficient vector.**

Every original row of the actual restricted product vector reads down
to $ne_0$, with the same coefficient and original index.

Source: derived here. -/
theorem semilinearShiftRestrictedProductElement_π (n : N) (i : ℕ) :
    (Pi.π (fun i : ℕ => BR.obj (op i)) i
      (semilinearShiftRestrictedProductElement σ n)).down = Finsupp.single 0 n := by
  have h := congrArg (fun f => (f
      (show F.obj (sequentialProduct BN) from
        (show sequentialProduct BN from moduleDirectSumShiftLiftedProductLinear S n))).down)
    (restrictionSequentialProductIso_hom_π σ BN i)
  simpa only [semilinearShiftRestrictedProductElement, ModuleCat.comp_apply,
    ModuleCat.restrictScalars.map_apply, moduleDirectSumShiftLiftedProductLinear_π] using h

/-- **Original semilinear coefficient-vector naturality on actual products.**

The native product map sends the original lifted vector of $m$ to the
actual restricted target vector of $f(m)$. Equality is proved by the
original product projections and canonical down-readouts.

Source: derived here. -/
theorem semilinearShiftProductElement_map (f : M →ₛₗ[σ] N) (m : M) :
    sequentialProductMap (semilinearShiftTowerMap σ f)
        (show sequentialProduct AM from moduleDirectSumShiftLiftedProductLinear R m) =
      semilinearShiftRestrictedProductElement σ (f m) := by
  apply (ModuleCat.mono_iff_injective (ModuleCat.piIsoPi
    (fun i : ℕ => BR.obj (op i))).hom).1 (by infer_instance)
  funext i
  apply (ULift.moduleEquiv : ULift.{max v w z, w} (ℕ →₀ N) ≃ₗ[S] ℕ →₀ N).injective
  have hπ := congrArg (fun h => (h
      (show sequentialProduct AM from moduleDirectSumShiftLiftedProductLinear R m)).down)
    (sequentialProductMap_π (semilinearShiftTowerMap σ f) i)
  have hleft := congrArg (fun h => (h
      (sequentialProductMap (semilinearShiftTowerMap σ f)
        (show sequentialProduct AM from moduleDirectSumShiftLiftedProductLinear R m))).down)
    (ModuleCat.piIsoPi_hom_ker_subtype (fun i : ℕ => BR.obj (op i)) i)
  have hright := congrArg (fun h => (h
      (semilinearShiftRestrictedProductElement σ (f m))).down)
    (ModuleCat.piIsoPi_hom_ker_subtype (fun i : ℕ => BR.obj (op i)) i)
  have hread : (Pi.π (fun i : ℕ => BR.obj (op i)) i
      (sequentialProductMap (semilinearShiftTowerMap σ f)
        (show sequentialProduct AM from moduleDirectSumShiftLiftedProductLinear R m))).down =
      Finsupp.single 0 (f m) := by
    simpa [semilinearShiftTowerMap, semilinearShiftRestrictedRow,
      semilinearShiftLiftedRow, moduleDirectSumShiftLiftedProductLinear_π] using hπ
  exact hleft.trans (hread.trans
    ((semilinearShiftRestrictedProductElement_π σ (f m) i).symm.trans hright.symm))

/-- **Actual original lifted coefficient class transported along the ring map.**

The actual semilinear Roos map sends the original lifted $R$-class of
$m$ to the original lifted $S$-class of $f(m)$, viewed in the native
restricted module. The equation uses the earned quotient projection.

Source: derived here. -/
theorem semilinearShiftRoosClass_map (f : M →ₛₗ[σ] N) (m : M) :
    semilinearShiftRoosMap σ f
        (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m) =
      (show F.obj (sequentialLimOne BN) from
        (show sequentialLimOne BN from moduleDirectSumShiftLiftedRoosClass S (f m))) := by
  have h := congrArg (fun h => h
      (show sequentialProduct AM from moduleDirectSumShiftLiftedProductLinear R m))
    (sequentialLimOneπ_comp_map (semilinearShiftTowerMap σ f))
  have hq := congrArg (fun h => h
      (semilinearShiftRestrictedProductElement σ (f m)))
    (restrictionSequentialLimOneIso_π σ BN)
  rw [semilinearShiftProductElement_map] at h
  change (restrictionSequentialLimOneIso σ BN).hom
      (sequentialLimOneMap (semilinearShiftTowerMap σ f)
        (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m)) = _
  rw [h]
  simpa [semilinearShiftRestrictedProductElement, Category.assoc,
    ModuleCat.restrictScalars.map_apply] using hq

/-- **Exact original coefficient-kernel criterion for semilinear Roos transport.**

The actual transported coefficient class is zero exactly when $f(m)=0$.
Native restriction changes the scalar action but preserves the original
underlying target coefficient and its proved lifted class zero criterion.

Source: derived here. -/
theorem semilinearShiftRoosClass_map_eq_zero_iff (f : M →ₛₗ[σ] N) (m : M) :
    semilinearShiftRoosMap σ f
        (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m) = 0 ↔
      f m = 0 := by
  rw [semilinearShiftRoosClass_map]
  exact moduleDirectSumShiftLiftedRoosClass_eq_zero_iff S (f m)

end CochainComplex.NegativeCyclic
