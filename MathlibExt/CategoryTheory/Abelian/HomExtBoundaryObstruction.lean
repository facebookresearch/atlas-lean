/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.CategoryTheory.Abelian.HomExtBoundaryCoefficients
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The actual quotient of Hom extension obstructions

For an actual short exact `S` in an abelian category `C : Type u` with
`Category.{v} C` and `HasExt.{w} C`, the quotient of `Hom(S.X₁,Y)` by restrictions
from `S.X₂` is canonically the kernel of the native Ext map
`Ext¹(S.X₃,Y) → Ext¹(S.X₂,Y)`. The quotient carrier may be in universe `v` while
the Ext kernel is in universe `w`; the comparison is an additive equivalence.

Source: native `Ext.δ_exact₁`, `Ext.δ_exact₃`, and the native quotient first
isomorphism theorem. The maps and kernels are those of the original `S`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace ShortComplex

variable [Preadditive C]

/-- **The quotient of actual restrictions.**
For `C : Type u` with `Category.{v} C`, `Preadditive C`, an actual short
complex `S : ShortComplex C`, and `Y : C`, the additive obstruction group is
\[
  \mathcal O_S(Y)=\operatorname{Hom}(S_1,Y)/
    \operatorname{im}(\operatorname{Hom}(S_2,Y)\xrightarrow{S.f^*}
      \operatorname{Hom}(S_1,Y)).
\]
The restriction homomorphism is the native preadditive coyoneda map.

Source: the ordinary additive quotient of the native restriction image. -/
def homExtensionObstruction (S : ShortComplex C) (Y : C) : Type v :=
  (S.X₁ ⟶ Y) ⧸ ((preadditiveCoyoneda.map S.f.op).app Y).hom.range

/-- **Additive group of the actual restriction quotient.**
For preadditive `C : Type u`, `Category.{v} C`, an actual short complex `S`, and
`Y : C`, the native additive quotient has group structure
\[
  \mathcal O_S(Y)=\operatorname{Hom}(S_1,Y)/\operatorname{im}(S.f^*).
\]

Source: the native additive quotient group instance. -/
instance (S : ShortComplex C) (Y : C) : AddCommGroup (S.homExtensionObstruction Y) :=
  inferInstanceAs (AddCommGroup
    ((S.X₁ ⟶ Y) ⧸ ((preadditiveCoyoneda.map S.f.op).app Y).hom.range))

end ShortComplex

variable [Abelian C] [HasExt.{w} C]

namespace ShortComplex.ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- **The exact kernel of the native Hom boundary.**
For an actual short exact `S` in the same abelian, morphism-universe `v`, and
Ext-universe `w` context, and `Y : C`, the actual subgroups satisfy
\[
  \ker\partial_{S,Y}=\operatorname{im}(S.f^*).
\]
The kernel is inside the original Hom group, not inside a supplied comparison.

Source: the proved actual Hom-extension criterion, with the native restriction
image. -/
lemma homExtensionBoundary_ker (Y : C) :
    (hS.homExtensionBoundary Y).ker =
      ((preadditiveCoyoneda.map S.f.op).app Y).hom.range := by
  apply AddSubgroup.ext
  intro a
  exact hS.homExtensionBoundary_eq_zero_iff a

/-- **The native boundary lands in the next restriction kernel.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, actual short exact
`S`, `Y : C`, and `a : S.X₁ ⟶ Y`, the signed boundary satisfies
\[
  S.g^*\partial_{S,Y}(a)=0\quad\text{in }\operatorname{Ext}^1(S_2,Y).
\]
The restriction is precomposition by native `Ext.mk₀ S.g`.

Source: derived here from native `comp_extClass_assoc` and additive
precomposition of the native signed boundary. -/
lemma homExtensionBoundary_comp_g (Y : C) (a : S.X₁ ⟶ Y) :
    (Abelian.Ext.mk₀ S.g).comp (hS.homExtensionBoundary Y a) (zero_add 1) = 0 := by
  have hz := map_zsmul ((Abelian.Ext.mk₀ S.g).precomp Y (zero_add 1)) (Int.negOnePow 1 : ℤ)
    (hS.extClass.comp (Abelian.Ext.mk₀ a) (by lia))
  simpa only [homExtensionBoundary_apply, Abelian.Ext.δ_apply, Units.smul_def,
    hS.comp_extClass_assoc, smul_zero] using hz

/-- **Corestriction to the actual Ext kernel.**
For an actual short exact `S` in abelian `C : Type u`, with `Category.{v} C`,
`HasExt.{w} C`, and `Y : C`, the additive map is
\[
  \widetilde\partial_{S,Y}:\operatorname{Hom}(S_1,Y)\to
  \ker(S.g^*:\operatorname{Ext}^1(S_3,Y)\to\operatorname{Ext}^1(S_2,Y)).
\]
Its underlying value is the native signed Hom-extension boundary.

Source: the proved vanishing of the next restriction, using the actual kernel
subgroup. -/
noncomputable def homExtensionBoundaryToKernel (Y : C) :
    (S.X₁ ⟶ Y) →+ ((Abelian.Ext.mk₀ S.g).precomp Y (zero_add 1)).ker where
  toFun a := ⟨hS.homExtensionBoundary Y a, hS.homExtensionBoundary_comp_g Y a⟩
  map_zero' := Subtype.ext (map_zero (hS.homExtensionBoundary Y))
  map_add' a b := Subtype.ext (map_add (hS.homExtensionBoundary Y) a b)

/-- **Value of the actual kernel corestriction.**
In the same abelian and `HasExt.{w}` context, for actual short exact `S`,
`Y : C`, and `a : S.X₁ ⟶ Y`,
\[
  (\widetilde\partial_{S,Y}(a)).\mathrm{val}=\partial_{S,Y}(a).
\]

Source: the defining subtype corestriction of the native boundary. -/
lemma homExtensionBoundaryToKernel_val (Y : C) (a : S.X₁ ⟶ Y) :
    (hS.homExtensionBoundaryToKernel Y a).val = hS.homExtensionBoundary Y a := rfl

/-- **Kernel of the actual corestriction.**
For actual short exact `S` in abelian `C : Type u`, with morphism universe `v`,
`HasExt.{w} C`, and `Y : C`,
\[
  \ker\widetilde\partial_{S,Y}=\operatorname{im}(S.f^*).
\]
Passing to the actual Ext-kernel subtype does not change the Hom kernel.

Source: derived here from subtype equality and the actual extension criterion. -/
lemma homExtensionBoundaryToKernel_ker (Y : C) :
    (hS.homExtensionBoundaryToKernel Y).ker =
      ((preadditiveCoyoneda.map S.f.op).app Y).hom.range := by
  apply AddSubgroup.ext
  intro a
  change hS.homExtensionBoundaryToKernel Y a = 0 ↔ ∃ b : S.X₂ ⟶ Y, S.f ≫ b = a
  constructor
  · intro ha
    apply (hS.homExtensionBoundary_eq_zero_iff a).1
    exact congrArg Subtype.val ha
  · intro ha
    apply Subtype.ext
    exact (hS.homExtensionBoundary_eq_zero_iff a).2 ha

/-- **Every element of the actual Ext kernel is a boundary.**
For actual short exact `S` in abelian `C : Type u`, with `Category.{v} C`,
`HasExt.{w} C`, and `Y : C`, the map
\[
  \widetilde\partial_{S,Y}:\operatorname{Hom}(S_1,Y)\to\ker S.g^*
\]
is surjective. The degree-zero lift supplied by Ext exactness is converted to
an actual Hom morphism by the native degree-zero bijection.

Source: native `Ext.δ_exact₃` and `Ext.mk₀_bijective`. -/
lemma homExtensionBoundaryToKernel_surjective (Y : C) :
    Function.Surjective (hS.homExtensionBoundaryToKernel Y) := by
  intro x
  obtain ⟨e, he⟩ := Abelian.Ext.δ_exact₃ hS x.val x.property rfl
  obtain ⟨a, ha⟩ := (Abelian.Ext.mk₀_bijective S.X₁ Y).2 e
  refine ⟨a, Subtype.ext ?_⟩
  change hS.homExtensionBoundary Y a = x.val
  rw [homExtensionBoundary_apply, ha]
  exact he

/-- **Actual Hom-quotient/Ext-kernel equivalence.**
For actual short exact `S` in abelian `C : Type u`, with `Category.{v} C`,
`HasExt.{w} C`, and `Y : C`, the canonical additive equivalence is
\[
  \mathcal O_S(Y)\simeq_+
  \ker(S.g^*:\operatorname{Ext}^1(S_3,Y)\to\operatorname{Ext}^1(S_2,Y)).
\]
The source quotient has universe `v`; the target kernel has universe `w`.
No equivalence or extension-surjectivity conclusion is supplied as a premise.

Source: native `QuotientAddGroup.liftEquiv`, applied to the earned kernel and
surjectivity of the actual boundary corestriction. -/
noncomputable def homExtensionObstructionEquiv (Y : C) :
    S.homExtensionObstruction Y ≃+
      ((Abelian.Ext.mk₀ S.g).precomp Y (zero_add 1)).ker :=
  QuotientAddGroup.liftEquiv _ (hS.homExtensionBoundaryToKernel_surjective Y)
    (hS.homExtensionBoundaryToKernel_ker Y).symm

/-- **Characteristic representative of the actual quotient equivalence.**
In the same abelian and `HasExt.{w}` context, for actual short exact `S`,
`Y : C`, and `a : S.X₁ ⟶ Y`, the representative equation is
\[
  \mathcal O_S(Y)\simeq\ker S.g^*:\quad [a]\longmapsto\partial_{S,Y}(a).
\]
The equality states the underlying Ext value of the actual kernel subtype.

Source: native `QuotientAddGroup.liftEquiv_mk` and the boundary corestriction. -/
lemma homExtensionObstructionEquiv_mk (Y : C) (a : S.X₁ ⟶ Y) :
    (hS.homExtensionObstructionEquiv Y (QuotientAddGroup.mk a)).val =
      hS.homExtensionBoundary Y a := rfl

end ShortComplex.ShortExact

end CategoryTheory
