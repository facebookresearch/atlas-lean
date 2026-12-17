/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.SemilinearShiftTowerTransport
public import Mathlib.CategoryTheory.Functor.Category

/-!
# Native identity and composition of semilinear shift transport

For rings $R,S,T$ and semilinear maps over
$\sigma:R\to S$ and $\rho:S\to T$, every lifted coefficient tower
uses the same fixed common carrier universe. The native restriction-of-
scalars identity and composition isomorphisms identify the original
transport endpoints; their components retain each underlying coefficient.

The actual tower map of the composed semilinear map agrees with the
ordered composite after these native endpoint charts. On the original
lifted coefficient classes, the actual Roos maps likewise retain the
original identity and ordered coefficient composition.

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

local instance : RingHomCompTriple σ ρ (ρ.comp σ) := ⟨rfl⟩

local notation "AM" => moduleDirectSumShiftTower R M ⋙
  ModuleCat.uliftFunctor.{max v w z, v} R
local notation "BN" => moduleDirectSumShiftTower S N ⋙
  ModuleCat.uliftFunctor.{max v w z, w} S
local notation "CP" => moduleDirectSumShiftTower T P ⋙
  ModuleCat.uliftFunctor.{max v w z, z} T

/-- **Native original identity-restriction chart of the lifted coefficient tower.**

The native restriction-of-scalars identity and functor right unitor give
an actual isomorphism from the identity-restricted original lifted tower
to the same original tower. Every component retains its coefficient.

Source: derived here. -/
def semilinearShiftRestrictionIdIso :
    AM ⋙ ModuleCat.restrictScalars (RingHom.id R) ≅ AM :=
  isoWhiskerLeft AM (ModuleCat.restrictScalarsId R) ≪≫ Functor.rightUnitor AM

/-- **Actual identity coefficient map of the original lifted tower.**

The native semilinear tower map of the identity coefficient is the
inverse identity-restriction chart. The two endpoints are identified only
through the actual native chart, with the common carrier fixed.

Source: derived here. -/
theorem semilinearShiftTowerMap_id :
    (show AM ⟶ AM ⋙ ModuleCat.restrictScalars (RingHom.id R) from
      semilinearShiftTowerMap (RingHom.id R) (LinearMap.id : M →ₗ[R] M)) =
        (semilinearShiftRestrictionIdIso (M := M)).inv := by
  ext i x
  change ULift.up ((Finsupp.mapRange.linearMap (LinearMap.id : M →ₗ[R] M)) x.down) = x
  rw [Finsupp.mapRange.linearMap_id]
  cases x
  rfl

/-- **Native original composition-restriction chart in the fixed common category.**

The native restriction composition and functor associator identify the
tower restricted along $\rho\circ\sigma$ with the original tower
restricted successively along $\rho$ and $\sigma$. No comparison is an input.

Source: derived here. -/
def semilinearShiftRestrictionCompIso :
    CP ⋙ ModuleCat.restrictScalars (ρ.comp σ) ≅
      (CP ⋙ ModuleCat.restrictScalars ρ) ⋙ ModuleCat.restrictScalars σ :=
  isoWhiskerLeft CP (ModuleCat.restrictScalarsComp σ ρ) ≪≫
    (Functor.associator CP (ModuleCat.restrictScalars ρ) (ModuleCat.restrictScalars σ)).symm

/-- **Actual ordered semilinear tower composition over the original ring maps.**

The direct tower map of $g\circ f$, followed by the native composition
chart, equals the ordered original tower map of $f$ followed by the
restricted original tower map of $g$. Every map uses one fixed common carrier.

Source: derived here. -/
theorem semilinearShiftTowerMap_comp (f : M →ₛₗ[σ] N) (g : N →ₛₗ[ρ] P) :
    (show AM ⟶ CP ⋙ ModuleCat.restrictScalars (ρ.comp σ) from
      semilinearShiftTowerMap (ρ.comp σ) (g.comp f)) ≫
        (semilinearShiftRestrictionCompIso σ ρ (P := P)).hom =
      (show AM ⟶ BN ⋙ ModuleCat.restrictScalars σ from semilinearShiftTowerMap σ f) ≫
        whiskerRight (show BN ⟶ CP ⋙ ModuleCat.restrictScalars ρ from
          semilinearShiftTowerMap ρ g) (ModuleCat.restrictScalars σ) := by
  ext i x
  change ULift.up (semilinearShiftRows (ρ.comp σ) (g.comp f) x.down) =
    ULift.up (semilinearShiftRows ρ g (semilinearShiftRows σ f x.down))
  congr 1
  exact congrArg (fun h => h x.down) (semilinearShiftRows_comp σ ρ f g)

/-- **Actual identity Roos readout on original coefficient classes.**

The actual identity semilinear Roos map sends the original lifted class
of $m$ to that same original class, viewed through native identity
restriction. This is the original coefficient-class transport equation.

Source: derived here. -/
theorem semilinearShiftRoosClass_id (m : M) :
    semilinearShiftRoosMap (RingHom.id R) (LinearMap.id : M →ₗ[R] M)
        (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m) =
      (show (ModuleCat.restrictScalars (RingHom.id R)).obj (sequentialLimOne AM) from
        (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m)) :=
  semilinearShiftRoosClass_map (RingHom.id R) (LinearMap.id : M →ₗ[R] M) m

/-- **Actual ordered coefficient-class composition of semilinear Roos transport.**

The direct transport along $\rho\circ\sigma$ sends the original
lifted class of $m$ to the original lifted class of $g(f(m))$.
This is the coefficient readout of the actual composed ring-map transport.

Source: derived here. -/
theorem semilinearShiftRoosClass_comp_readout (f : M →ₛₗ[σ] N) (g : N →ₛₗ[ρ] P) (m : M) :
    semilinearShiftRoosMap (ρ.comp σ) (g.comp f)
        (show sequentialLimOne AM from moduleDirectSumShiftLiftedRoosClass R m) =
      (show (ModuleCat.restrictScalars (ρ.comp σ)).obj (sequentialLimOne CP) from
        (show sequentialLimOne CP from moduleDirectSumShiftLiftedRoosClass T (g (f m)))) :=
  semilinearShiftRoosClass_map (ρ.comp σ) (g.comp f) m

end CochainComplex.NegativeCyclic
