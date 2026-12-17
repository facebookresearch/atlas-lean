/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.SemilinearPrincipalTorOne
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Fixed common-carrier additive maps of original principal Tor-one groups

The original principal first-Tor computations belong to additive-group
categories with independent ring and coefficient universes. Fix one
carrier height containing all three original groups. Their actual
semilinear-coefficient maps are lifted by the canonical down/up operation
into this one additive-group category.

The lifted morphism has the original map as its down-readout. Identity,
ordered composition, and the native connecting-coefficient equation
retain the original presentations and target regularity hypotheses.
No extra module structure on the Tor groups or target regularity
transport property is imposed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uS uT v w z

namespace ModuleCat.RegularElement

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
variable (σ : R →+* S) (ρ : S →+* T)
variable (M : ModuleCat.{max uR v} R) (N : ModuleCat.{max uS w} S)
  (P : ModuleCat.{max uT z} T)

local instance : RingHomCompTriple σ ρ (ρ.comp σ) := ⟨rfl⟩

/-- **Actual common-carrier morphism of original semilinear-coefficient Tor maps.**

The lifted additive map sends $x$ to the canonical up-lift of the
original Tor-one map applied to $x$'s down-readout. All groups use the
same fixed carrier height before forming categorical compositions.

Source: derived here. -/
def semilinearPrincipalTorOneCommonMap (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N) :
    AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a))) ⟶
      AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uS, w} S N).leftDerived 1).obj (quotient.{uS, w} S (σ a)))) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ULift.up (semilinearPrincipalTorOneMap σ M N a ha hσa f x.down)
      map_zero' := by
        change ULift.up (semilinearPrincipalTorOneMap σ M N a ha hσa f 0) = ULift.up 0
        congr 1
        exact map_zero _
      map_add' x y := by
        change ULift.up (semilinearPrincipalTorOneMap σ M N a ha hσa f (x.down + y.down)) =
          ULift.up (semilinearPrincipalTorOneMap σ M N a ha hσa f x.down +
            semilinearPrincipalTorOneMap σ M N a ha hσa f y.down)
        congr 1
        exact map_add _ _ _ }

/-- **Canonical original down-readout of the common-carrier Tor map.**

The actual lifted morphism reads down to the same original native
principal Tor-one map, preserving its coefficient, scalar, and presentation.

Source: derived here. -/
theorem semilinearPrincipalTorOneCommonMap_down (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N)
    (x : AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a)))) :
    ((semilinearPrincipalTorOneCommonMap σ M N a ha hσa f) x).down =
      semilinearPrincipalTorOneMap σ M N a ha hσa f x.down := rfl

/-- **Actual common-carrier identity law.**

The actual lifted Tor map of identity ring and coefficient maps is the
identity on the original lifted first-Tor group in the fixed carrier.

Source: derived here. -/
theorem semilinearPrincipalTorOneCommonMap_id (a : R) (ha : IsLeftRegular a) :
    (show AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a))) ⟶
        AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a))) from
      semilinearPrincipalTorOneCommonMap (RingHom.id R) M M a ha ha
        (LinearMap.id : M →ₗ[R] M)) = 𝟙 _ := by
  ext x
  change ULift.up (semilinearPrincipalTorOneMap (RingHom.id R) M M a ha ha
      (LinearMap.id : M →ₗ[R] M) x.down) = x
  rw [semilinearPrincipalTorOneMap_id]
  cases x
  rfl

/-- **Actual ordered common-carrier composition law.**

For original regular scalars in all three rings, the lifted Tor map of
$g\circ f$ is the ordered categorical composite of the two original
lifted maps. Every endpoint uses the same fixed carrier height.

Source: derived here. -/
theorem semilinearPrincipalTorOneCommonMap_comp (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (hρσa : IsLeftRegular (ρ (σ a)))
    (f : M →ₛₗ[σ] N) (g : N →ₛₗ[ρ] P) :
    (show AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a))) ⟶
        AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uT, z} T P).leftDerived 1).obj (quotient.{uT, z} T (ρ (σ a))))) from
      semilinearPrincipalTorOneCommonMap (ρ.comp σ) M P a ha hρσa (g.comp f)) =
      (show AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a))) ⟶
          AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uS, w} S N).leftDerived 1).obj (quotient.{uS, w} S (σ a)))) from
        semilinearPrincipalTorOneCommonMap σ M N a ha hσa f) ≫
      (show AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uS, w} S N).leftDerived 1).obj (quotient.{uS, w} S (σ a)))) ⟶
          AddCommGrpCat.of (ULift.{max uR uS uT v w z}
      (((rightTensorGroup.{uT, z} T P).leftDerived 1).obj (quotient.{uT, z} T (ρ (σ a))))) from
        semilinearPrincipalTorOneCommonMap ρ N P (σ a) hσa hρσa g) := by
  ext x
  change ULift.up (semilinearPrincipalTorOneMap (ρ.comp σ) M P a ha hρσa (g.comp f) x.down) =
    ULift.up (semilinearPrincipalTorOneMap ρ N P (σ a) hσa hρσa g
      (semilinearPrincipalTorOneMap σ M N a ha hσa f x.down))
  congr 1
  exact congrArg (fun h => h x.down) (semilinearPrincipalTorOneMap_comp σ ρ M N P
    a ha hσa hρσa f g)

end ModuleCat.RegularElement
