/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SemilinearScalarCokernel
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementTor

/-!
# Actual semilinear maps between principal first-Tor computations

For rings $R,S$ and $\sigma:R\to S$, assume that $a$ is left regular
in $R$ and $\sigma(a)$ is left regular in $S$. The published original
projective-presentation computations identify each principal first-Tor
group with the actual additive scalar kernel of its coefficient module.

A semilinear coefficient map $f:M\to_\sigma N$ gives an actual map
between those two first-Tor groups through the earned kernel computations.
Its coefficient readout and native connecting reader commute with $f$.
Identity and ordered composition use the same original isomorphisms and
kernel maps. Neither target scalar regularity nor any Tor comparison
isomorphism is inferred from the ring map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta
open SemilinearScalar

universe uR uS uT v w z

namespace ModuleCat.RegularElement

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
variable (σ : R →+* S) (ρ : S →+* T)
variable (M : ModuleCat.{max uR v} R) (N : ModuleCat.{max uS w} S)
  (P : ModuleCat.{max uT z} T)

local instance : RingHomCompTriple σ ρ (ρ.comp σ) := ⟨rfl⟩

/-- **Actual semilinear first-Tor map between original principal presentations.**

For left-regular $a$ and $\sigma(a)$, the actual map is the original
source Tor-to-kernel computation, followed by the semilinear scalar-kernel
map, followed by the inverse original target computation. All three maps
are specified by the actual presentation and coefficient data.

Source: derived here. -/
def semilinearPrincipalTorOneMap (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N) :
    ((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a) →+
      ((rightTensorGroup.{uS, w} S N).leftDerived 1).obj (quotient.{uS, w} S (σ a)) :=
  (principalRightTorOneIso.{uS, w} S N (σ a) hσa).inv.hom.comp
    ((SemilinearScalar.kernelMap σ a f).comp
      (principalRightTorOneIso.{uR, v} R M a ha).hom.hom)

/-- **Original scalar-kernel readout of the actual semilinear first-Tor map.**

The target original kernel computation of the transported class is exactly
$f$ applied through the actual source scalar-kernel computation. The
proof uses the native target isomorphism inverse law.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_kernel_readout (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N)
    (x : ((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a)) :
    (principalRightTorOneIso.{uS, w} S N (σ a) hσa).hom.hom
        (semilinearPrincipalTorOneMap σ M N a ha hσa f x) =
      SemilinearScalar.kernelMap σ a f
        ((principalRightTorOneIso.{uR, v} R M a ha).hom.hom x) := by
  have h := congrArg (fun g => g.hom
      (SemilinearScalar.kernelMap σ a f
        ((principalRightTorOneIso.{uR, v} R M a ha).hom.hom x)))
    (principalRightTorOneIso.{uS, w} S N (σ a) hσa).inv_hom_id
  exact h

/-- **Actual original coefficient-inclusion readout of semilinear first-Tor transport.**

The target scalar-annihilator inclusion reads the transported class as
$f$ of the original source inclusion. This is the same coefficient map
and the same original scalar-kernel computations.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_coefficient_readout (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N)
    (x : ((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a)) :
    (show N from (annihilatorInclusion S N (σ a)).hom
        ((principalRightTorOneIso.{uS, w} S N (σ a) hσa).hom.hom
          (semilinearPrincipalTorOneMap σ M N a ha hσa f x))) =
      f (show M from (annihilatorInclusion R M a).hom
        ((principalRightTorOneIso.{uR, v} R M a ha).hom.hom x)) := by
  rw [semilinearPrincipalTorOneMap_kernel_readout]
  rfl

/-- **Native original source connecting reader of a principal Tor-one class.**

The actual reader is the native degree-zero presentation connecting map,
followed by the original from-derived-zero map and regular tensor unit
comparison. Its value is an original coefficient in $M$.

Source: derived here. -/
def principalTorOneConnectingCoefficient (a : R) (ha : IsLeftRegular a)
    (x : ((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a)) : M :=
  show M from
    (LDdelta (rightTensorGroup.{uR, v} R M) 0 (sequence.{uR, v} R a)
      (sequence_shortExact.{uR, v} R a ha) ≫
        (rightTensorGroup.{uR, v} R M).fromLeftDerivedZero.app (rightRegular.{uR, v} R) ≫
          (regularRightTensorUnitIso.{uR, v} R M).hom).hom x

/-- **Actual original kernel inclusion equals the native connecting coefficient reader.**

The original Tor-to-annihilator computation reads into $M$ as the same
native presentation connecting map and regular unit comparison.
This is the published actual normalization equation evaluated on a class.

Source: derived here. -/
theorem principalTorOneConnectingCoefficient_eq (a : R) (ha : IsLeftRegular a)
    (x : ((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a)) :
    (show M from (annihilatorInclusion R M a).hom
      ((principalRightTorOneIso.{uR, v} R M a ha).hom.hom x)) =
      principalTorOneConnectingCoefficient M a ha x :=
  congrArg (fun g => g.hom x) (principalRightTorOneIso_hom_inclusion.{uR, v} R M a ha)

/-- **Actual native connecting-reader naturality of semilinear first-Tor transport.**

The target native connecting coefficient of the actual transported class
is $f$ of the source native connecting coefficient. Both readers are the
original presentation maps, with their original signs and regular unit
comparisons.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_connecting_readout (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N)
    (x : ((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a)) :
    principalTorOneConnectingCoefficient N (σ a) hσa
        (semilinearPrincipalTorOneMap σ M N a ha hσa f x) =
      f (principalTorOneConnectingCoefficient M a ha x) := by
  rw [← principalTorOneConnectingCoefficient_eq,
    semilinearPrincipalTorOneMap_coefficient_readout, principalTorOneConnectingCoefficient_eq]

/-- **Identity law for the actual semilinear principal first-Tor computation.**

For the identity ring and coefficient maps and the same original
regularity witness, the actual first-Tor map is the additive identity.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_id (a : R) (ha : IsLeftRegular a) :
    semilinearPrincipalTorOneMap (RingHom.id R) M M a ha ha
      (LinearMap.id : M →ₗ[R] M) = AddMonoidHom.id _ := by
  ext x
  simp only [semilinearPrincipalTorOneMap, SemilinearScalar.kernelMap_id,
    AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  exact congrArg (fun g => g.hom x) (principalRightTorOneIso.{uR, v} R M a ha).hom_inv_id

/-- **Ordered semilinear first-Tor composition through the original middle computation.**

Assume the actual scalars $a$, $\sigma(a)$, and $\rho(\sigma(a))$
are left regular in their respective rings. The direct first-Tor map of
$g\circ f$ is the ordered composite of the two actual original maps.
No regularity transport property of the ring maps is assumed.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_comp (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (hρσa : IsLeftRegular (ρ (σ a)))
    (f : M →ₛₗ[σ] N) (g : N →ₛₗ[ρ] P) :
    semilinearPrincipalTorOneMap (ρ.comp σ) M P a ha hρσa (g.comp f) =
      (semilinearPrincipalTorOneMap ρ N P (σ a) hσa hρσa g).comp
        (semilinearPrincipalTorOneMap σ M N a ha hσa f) := by
  ext x
  have hmid := semilinearPrincipalTorOneMap_kernel_readout σ M N a ha hσa f x
  simp only [semilinearPrincipalTorOneMap, AddMonoidHom.comp_apply] at hmid ⊢
  rw [hmid]
  rw [SemilinearScalar.kernelMap_comp]
  rfl

/-- **Actual semilinear first-Tor map is injective under injective coefficients.**

If the original coefficient map $f$ is injective, the actual first-Tor
map is injective through the original kernel computations. The ring
regularity assumptions are exactly those required for those computations.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_injective (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N) (hf : Function.Injective f) :
    Function.Injective (semilinearPrincipalTorOneMap σ M N a ha hσa f) := by
  intro x y h
  apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{uR, v} R M a ha).hom).1
    (by infer_instance)
  apply SemilinearScalar.kernelMap_injective σ a f hf
  have ht := congrArg (principalRightTorOneIso.{uS, w} S N (σ a) hσa).hom.hom h
  simpa only [semilinearPrincipalTorOneMap_kernel_readout] using ht

end ModuleCat.RegularElement
