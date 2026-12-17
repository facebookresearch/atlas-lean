/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AcyclicShortExactClosure
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Additive

/-!
# Left-exact transport of an acyclic short exact sequence

An additive left-exact functor sends a short exact sequence to a short exact sequence
when its first derived functor vanishes on the kernel object. The epimorphism is obtained
from the original derived connecting sequence and the canonical degree-zero comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [HasInjectiveResolutions D]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- **An epimorphism after \(G\).**

Vanishing on the kernel object makes the original mapped projection epic.

Source: derived here. -/
theorem epi_map_of_shortExact_isZero_rightDerived_one
    (S : ShortComplex D) (hS : S.ShortExact)
    (h₁ : IsZero ((G.rightDerived 1).obj S.X₁)) : Epi (G.map S.g) := by
  obtain ⟨w, h⟩ := RDexact_C G 0 S hS
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  have hg : RDdelta G 0 S hS (injectiveResolution S.X₁)
      (injectiveResolution S.X₃) = 0 := h₁.eq_zero_of_tgt _
  haveI : Epi ((G.rightDerived 0).map S.g) := h.epi_f hg
  exact epi_of_epi_fac (G.rightDerivedZeroIsoSelf.hom.naturality S.g).symm

/-- **Short exactness after \(G\).**

The mapped short exact sequence is short exact when `R¹G` vanishes on its
original kernel object.

Source: derived here. -/
theorem shortExact_map_of_isZero_rightDerived_one
    (S : ShortComplex D) (hS : S.ShortExact)
    (h₁ : IsZero ((G.rightDerived 1).obj S.X₁)) : (S.map G).ShortExact := by
  haveI : Mono S.f := hS.mono_f
  haveI : Epi (G.map S.g) := epi_map_of_shortExact_isZero_rightDerived_one G S hS h₁
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel G inferInstance inferInstance)
    inferInstance inferInstance

end CategoryTheory.Functor
