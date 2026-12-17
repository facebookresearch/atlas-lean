/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.SemilinearPrincipalTorOne

/-!
# Exact kernel criteria for actual semilinear principal Tor-one maps

Assume the original source scalar and its target image are left regular
in their own rings. The actual principal first-Tor map is computed through
the original source and target scalar-kernel isomorphisms.

Its injectivity and surjectivity are therefore exactly those of the
actual semilinear scalar-kernel map. Concrete coefficient bijectivity
then earns an additive Tor-one equivalence, without assuming any
base-ring comparison isomorphism or ring-map surjectivity.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits SemilinearScalar

universe uR uS v w

namespace ModuleCat.RegularElement

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable (σ : R →+* S) (M : ModuleCat.{max uR v} R) (N : ModuleCat.{max uS w} S)

/-- **Actual first-Tor injectivity follows from actual scalar-kernel injectivity.**

If the actual kernel map is injective, the computed semilinear principal
Tor-one map is injective through the earned original kernel computations.
No injectivity of the full coefficient or ring map is required.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_injective_of_kernel (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N)
    (hf : Function.Injective (SemilinearScalar.kernelMap σ a f)) :
    Function.Injective (semilinearPrincipalTorOneMap σ M N a ha hσa f) := by
  intro x y h
  apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{uR, v} R M a ha).hom).1
    (by infer_instance)
  apply hf
  have ht := congrArg (principalRightTorOneIso.{uS, w} S N (σ a) hσa).hom.hom h
  simpa only [semilinearPrincipalTorOneMap_kernel_readout] using ht

/-- **Exact scalar-kernel injectivity criterion for the actual first-Tor map.**

The computed semilinear principal Tor-one map is injective precisely
when the actual original scalar-kernel map is injective. Both directions
use the same earned native presentation computations.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_injective_iff_kernel (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N) :
    Function.Injective (semilinearPrincipalTorOneMap σ M N a ha hσa f) ↔
      Function.Injective (SemilinearScalar.kernelMap σ a f) := by
  constructor
  · intro h m n hmn
    let eR := principalRightTorOneIso.{uR, v} R M a ha
    let eS := principalRightTorOneIso.{uS, w} S N (σ a) hσa
    have hm : eR.hom.hom (eR.inv.hom m) = m :=
      congrArg (fun g => g.hom m) eR.inv_hom_id
    have hn : eR.hom.hom (eR.inv.hom n) = n :=
      congrArg (fun g => g.hom n) eR.inv_hom_id
    have ht : semilinearPrincipalTorOneMap σ M N a ha hσa f (eR.inv.hom m) =
        semilinearPrincipalTorOneMap σ M N a ha hσa f (eR.inv.hom n) := by
      apply (AddCommGrpCat.mono_iff_injective eS.hom).1 (by infer_instance)
      rw [semilinearPrincipalTorOneMap_kernel_readout,
        semilinearPrincipalTorOneMap_kernel_readout, hm, hn]
      exact hmn
    have hx := congrArg eR.hom.hom (h ht)
    simpa only [hm, hn] using hx
  · exact semilinearPrincipalTorOneMap_injective_of_kernel σ M N a ha hσa f

/-- **Actual scalar-kernel surjectivity gives actual first-Tor surjectivity.**

For a target Tor-one class, take its original kernel readout and an
actual source-kernel preimage. The inverse source presentation computation
then supplies an actual source Tor-one preimage.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_surjective_of_kernel (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N)
    (hf : Function.Surjective (SemilinearScalar.kernelMap σ a f)) :
    Function.Surjective (semilinearPrincipalTorOneMap σ M N a ha hσa f) := by
  intro y
  let eR := principalRightTorOneIso.{uR, v} R M a ha
  let eS := principalRightTorOneIso.{uS, w} S N (σ a) hσa
  obtain ⟨m, hm⟩ := hf (eS.hom.hom y)
  refine ⟨eR.inv.hom m, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective eS.hom).1 (by infer_instance)
  have hR : eR.hom.hom (eR.inv.hom m) = m :=
    congrArg (fun g => g.hom m) eR.inv_hom_id
  rw [semilinearPrincipalTorOneMap_kernel_readout, hR]
  exact hm

/-- **Exact actual scalar-kernel surjectivity criterion for first-Tor transport.**

The computed first-Tor map is surjective precisely when its actual
scalar-kernel map is surjective. The reverse implication reads an actual
Tor preimage through the original source presentation computation.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_surjective_iff_kernel (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N) :
    Function.Surjective (semilinearPrincipalTorOneMap σ M N a ha hσa f) ↔
      Function.Surjective (SemilinearScalar.kernelMap σ a f) := by
  constructor
  · intro h n
    let eS := principalRightTorOneIso.{uS, w} S N (σ a) hσa
    obtain ⟨x, hx⟩ := h (eS.inv.hom n)
    refine ⟨(principalRightTorOneIso.{uR, v} R M a ha).hom.hom x, ?_⟩
    have ht := congrArg eS.hom.hom hx
    have hS : eS.hom.hom (eS.inv.hom n) = n :=
      congrArg (fun g => g.hom n) eS.inv_hom_id
    simpa only [semilinearPrincipalTorOneMap_kernel_readout, hS] using ht
  · exact semilinearPrincipalTorOneMap_surjective_of_kernel σ M N a ha hσa f

/-- **Concrete coefficient bijectivity earns actual first-Tor bijectivity.**

If the original semilinear coefficient map is bijective, the actual
scalar-kernel map is bijective and so is the computed principal first-Tor
map. Both source and target regularity are retained explicitly.

Source: derived here. -/
theorem semilinearPrincipalTorOneMap_bijective (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Function.Bijective (semilinearPrincipalTorOneMap σ M N a ha hσa f) :=
  ⟨semilinearPrincipalTorOneMap_injective σ M N a ha hσa f hf.1,
    semilinearPrincipalTorOneMap_surjective_of_kernel σ M N a ha hσa f
      (SemilinearScalar.kernelMap_surjective_of_bijective σ a f hf)⟩

/-- **Earned additive first-Tor equivalence from actual bijective coefficients.**

The computed original principal Tor-one map is the forward map of an
additive equivalence when the semilinear coefficient map is bijective.
No base-change or Tor comparison isomorphism is supplied as input.

Source: derived here. -/
def semilinearPrincipalTorOneEquivOfBijective (a : R) (ha : IsLeftRegular a)
    (hσa : IsLeftRegular (σ a)) (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    ((rightTensorGroup.{uR, v} R M).leftDerived 1).obj (quotient.{uR, v} R a) ≃+
      ((rightTensorGroup.{uS, w} S N).leftDerived 1).obj (quotient.{uS, w} S (σ a)) :=
  AddEquiv.ofBijective (semilinearPrincipalTorOneMap σ M N a ha hσa f)
    (semilinearPrincipalTorOneMap_bijective σ M N a ha hσa f hf)

end ModuleCat.RegularElement
