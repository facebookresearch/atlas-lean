/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleQuotientRowIntrinsicDelta

/-!
# Original inclusion and quotient maps between the earned short exact rows

For compatible Kᵢ in a genuine original short exact module row, the native
submodule inclusions form a restricted-to-ambient sequence map and native mkQ
forms an ambient-to-quotient sequence map. Their two squares use the actual
original maps. When the structural submodule conditions earn both rows short
exact, native single-triangle naturality relates their original connecting maps.
No snake input or replacement δ construction is required for these maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v t

variable {R : Type uR} [Ring R]
  {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
  (K₁ : Submodule R S.X₁) (K₂ : Submodule R S.X₂) (K₃ : Submodule R S.X₃)
  (hf : K₁ ≤ K₂.comap S.f.hom) (hg : K₂ ≤ K₃.comap S.g.hom)

/-- **Actual native submodule inclusions form the original restricted-to-ambient row map.**
For compatible Kᵢ, the three components are ModuleCat.ofHom Kᵢ.subtype.
They commute with the restricted and original maps by their native value formulas,
so the map uses exactly the original submodule rows without assumed exactness or splitting.

Source: derived here.
-/
def compatibleSubmoduleRowInclusion : compatibleSubmoduleRow (S := S) K₁ K₂ K₃ hf hg ⟶ S where
  τ₁ := ModuleCat.ofHom K₁.subtype
  τ₂ := ModuleCat.ofHom K₂.subtype
  τ₃ := ModuleCat.ofHom K₃.subtype
  comm₁₂ := by rfl
  comm₂₃ := by rfl

/-- **Actual native quotient projections form the original ambient-to-quotient row map.**
For compatible Kᵢ, the three components are ModuleCat.ofHom Kᵢ.mkQ.
Their squares are the native mapQ representative identities for S.f,S.g,
so this actual sequence map retains the original module and quotient carriers.

Source: derived here.
-/
def compatibleQuotientRowProjection : S ⟶ compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg where
  τ₁ := ModuleCat.ofHom K₁.mkQ
  τ₂ := ModuleCat.ofHom K₂.mkQ
  τ₃ := ModuleCat.ofHom K₃.mkQ
  comm₁₂ := by rfl
  comm₂₃ := by rfl

/-- **The composite original inclusion/projection map is zero in all three components.**
For compatible Kᵢ, each original submodule element maps to its zero quotient
class. Thus the actual restricted-to-ambient map followed by the native projection
is the zero row morphism, with no expected sequence or hidden representative choice.

Source: derived here.
-/
theorem compatibleSubmoduleRowInclusion_comp_QuotientProjection :
    compatibleSubmoduleRowInclusion K₁ K₂ K₃ hf hg ≫
        compatibleQuotientRowProjection K₁ K₂ K₃ hf hg = 0 := by
  apply ShortComplex.hom_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Submodule.Quotient.eq_zero_iff_mem.mpr x.property

section NativeDelta

variable [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  (hpre : K₂.comap S.f.hom = K₁) (himage : K₂.map S.g.hom = K₃)

/-- **The earned kernel-row intrinsic δ maps to the original ambient connecting map.**
For genuine S and original structural conditions, the actual submodule row is
short exact. Its native δ followed by shifted single(K₁.subtype) equals
single(K₃.subtype) followed by δS. This is the native inclusion row square,
with the original shift +1 and all kernel inclusions retained.

Source: derived here.
-/
theorem compatibleSubmoduleRow_singleDelta_inclusion :
    (compatibleSubmoduleRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom K₁.subtype))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom K₃.subtype) ≫ hS.singleδ :=
  ((compatibleSubmoduleRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).singleTriangle.map hS
    (compatibleSubmoduleRowInclusion K₁ K₂ K₃ hf hg)).comm₃.symm

/-- **The original ambient intrinsic δ maps to the earned quotient-row connecting map.**
For genuine S and structural submodule conditions, native projection gives
δS;single(K₁.mkQ)[1]=single(K₃.mkQ);δquotient. The quotient row is earned
from the actual preimage/image hypotheses, not an expected δ or ShortExact premise.

Source: derived here.
-/
theorem compatibleQuotientRow_singleDelta_projection :
    hS.singleδ ≫ ((singleFunctor (ModuleCat.{v} R) 0).map
        (ModuleCat.ofHom K₁.mkQ))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom K₃.mkQ) ≫
        (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).singleδ :=
  (hS.singleTriangle.map
    (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage)
    (compatibleQuotientRowProjection K₁ K₂ K₃ hf hg)).comm₃.symm

end NativeDelta

end CategoryTheory.ShortComplex
