/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionSequence
public import MathlibExt.Algebra.Homology.ShortComplex.ExtObstruction

/-!
# The Ext obstruction of a homology extension

Let S be a short exact sequence of c-complexes in an abelian category C,
and let k→i→j be actual arrows of c. The native homology exact sequence
produces E = coker(δₖ,ᵢ) → Hᵢ(S₂) → ker(δᵢ,ⱼ). Its Ext¹ class is an
obstruction to lifting an actual map into the kernel through Hᵢ(S.g).
Dually, it obstructs extending a map from the cokernel through Hᵢ(S.f).

The criteria use the original homology maps, the canonical quotient π,
and the canonical kernel inclusion ι. They do not require projectivity,
injectivity, flatness, or a splitting. Morphisms of short exact sequences
satisfy the usual covariant/contravariant extension-class identity.
The category, Hom, shape-index and Ext universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe e u v w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I}
  {S T : ShortComplex (HomologicalComplex C c)}

/-- For a short exact sequence S of c-complexes in abelian C and actual
arrows k→i→j, the canonical homology extension has class in
Ext¹(ker δᵢ,ⱼ, coker δₖ,ᵢ), in independently chosen Ext universe e. -/
def homologyExtensionClass [HasExt.{e} C] (hS : S.ShortExact)
    (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) :
    Ext.{e} (kernel (hS.δ i j hij)) (cokernel (hS.δ k i hki)) 1 :=
  (hS.homologyExtensionSequence_shortExact k i j hki hij).extClass

/-- A map φ:S→T of short exact sequences of c-complexes carries the
homology extension class covariantly on cokernels and contravariantly
on kernels. Both maps are the actual components of the canonical
extension map, at the same shape arrows k→i→j and Ext universe e. -/
theorem homologyExtensionClass_naturality [HasExt.{e} C]
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionClass hS k i j hki hij).comp
        (Ext.mk₀ (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₁)
        (add_zero 1) =
      (Ext.mk₀ (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₃).comp
        (homologyExtensionClass hT k i j hki hij) (zero_add 1) := by
  exact (hS.homologyExtensionSequence_shortExact k i j hki hij).extClass_naturality
    (hT.homologyExtensionSequence_shortExact k i j hki hij)
    (homologyExtensionSequenceMap φ hS hT k i j hki hij)

/-- For S short exact in abelian C and k→i→j, a map l:A→Hᵢ(S₂)
lifts u:A→ker δᵢ,ⱼ through the second extension arrow exactly when
l≫Hᵢ(S.g)=u≫ι. The kernel inclusion is monic, so no lift equality
or isomorphism is an additional hypothesis. -/
theorem homologyExtension_lift_eq_iff (hS : S.ShortExact)
    (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) {A : C}
    (l : A ⟶ S.X₂.homology i) (u : A ⟶ kernel (hS.δ i j hij)) :
    l ≫ (hS.homologyExtensionSequence k i j hki hij).g = u ↔
      l ≫ HomologicalComplex.homologyMap S.g i = u ≫ kernel.ι (hS.δ i j hij) := by
  have hg := hS.homologyExtensionSequence_g_ι k i j hki hij
  constructor
  · intro h
    rw [← hg, ← Category.assoc, h]
  · intro h
    apply (cancel_mono (kernel.ι (hS.δ i j hij))).1
    rw [Category.assoc, hg]
    exact h

/-- For S short exact in abelian C and k→i→j, a map r:Hᵢ(S₂)→A
extends v:coker δₖ,ᵢ→A through the first extension arrow exactly when
Hᵢ(S.f)≫r=π≫v. The cokernel quotient is epic, and all maps are
the canonical homology maps of the original sequence. -/
theorem homologyExtension_extension_eq_iff (hS : S.ShortExact)
    (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) {A : C}
    (r : S.X₂.homology i ⟶ A) (v : cokernel (hS.δ k i hki) ⟶ A) :
    (hS.homologyExtensionSequence k i j hki hij).f ≫ r = v ↔
      HomologicalComplex.homologyMap S.f i ≫ r = cokernel.π (hS.δ k i hki) ≫ v := by
  have hf := hS.homologyExtensionSequence_π_f k i j hki hij
  constructor
  · intro h
    rw [← hf, Category.assoc, h]
  · intro h
    apply (cancel_epi (cokernel.π (hS.δ k i hki))).1
    rw [← Category.assoc, hf]
    exact h

/-- Let S be short exact in abelian C, k→i→j actual shape arrows,
and u:A→ker δᵢ,ⱼ. There exists l:A→Hᵢ(S₂) with
l≫Hᵢ(S.g)=u≫ι precisely when Ext.mk₀(u) composed with the canonical
homology extension class vanishes in Ext¹(A,coker δₖ,ᵢ). -/
theorem homologyExtension_lift_iff_extClass_comp_eq_zero [HasExt.{e} C]
    (hS : S.ShortExact) (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j)
    {A : C} (u : A ⟶ kernel (hS.δ i j hij)) :
    (∃ l : A ⟶ S.X₂.homology i,
      l ≫ HomologicalComplex.homologyMap S.g i = u ≫ kernel.ι (hS.δ i j hij)) ↔
      (Ext.mk₀ u).comp (homologyExtensionClass hS k i j hki hij) (zero_add 1) = 0 := by
  have hE := hS.homologyExtensionSequence_shortExact k i j hki hij
  constructor
  · rintro ⟨l, hl⟩
    exact (exists_lift_iff_extClass_comp_eq_zero hE u).1
      ⟨l, (homologyExtension_lift_eq_iff hS k i j hki hij l u).2 hl⟩
  · intro hu
    obtain ⟨l, hl⟩ := (exists_lift_iff_extClass_comp_eq_zero hE u).2 hu
    exact ⟨l, (homologyExtension_lift_eq_iff hS k i j hki hij l u).1 hl⟩

/-- Let S be short exact in abelian C, k→i→j actual shape arrows,
and v:coker δₖ,ᵢ→A. There exists r:Hᵢ(S₂)→A with
Hᵢ(S.f)≫r=π≫v precisely when the canonical extension class composed
with Ext.mk₀(v) vanishes in Ext¹(ker δᵢ,ⱼ,A). -/
theorem homologyExtension_extension_iff_extClass_comp_eq_zero [HasExt.{e} C]
    (hS : S.ShortExact) (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j)
    {A : C} (v : cokernel (hS.δ k i hki) ⟶ A) :
    (∃ r : S.X₂.homology i ⟶ A,
      HomologicalComplex.homologyMap S.f i ≫ r = cokernel.π (hS.δ k i hki) ≫ v) ↔
      (homologyExtensionClass hS k i j hki hij).comp (Ext.mk₀ v) (add_zero 1) = 0 := by
  have hE := hS.homologyExtensionSequence_shortExact k i j hki hij
  constructor
  · rintro ⟨r, hr⟩
    exact (exists_extension_iff_extClass_comp_eq_zero hE v).1
      ⟨r, (homologyExtension_extension_eq_iff hS k i j hki hij r v).2 hr⟩
  · intro hv
    obtain ⟨r, hr⟩ := (exists_extension_iff_extClass_comp_eq_zero hE v).2 hv
    exact ⟨r, (homologyExtension_extension_eq_iff hS k i j hki hij r v).1 hr⟩

/-- The canonical homology extension of S, at actual arrows k→i→j in
an abelian category with Ext groups, admits a splitting exactly when
its Ext¹ class vanishes. This is a criterion for the earned extension,
without a splitting, projectivity or injectivity premise. -/
theorem homologyExtensionClass_eq_zero_iff_nonempty_splitting [HasExt.{e} C]
    (hS : S.ShortExact) (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyExtensionClass hS k i j hki hij = 0 ↔
      Nonempty (hS.homologyExtensionSequence k i j hki hij).Splitting :=
  extClass_eq_zero_iff_nonempty_splitting
    (hS.homologyExtensionSequence_shortExact k i j hki hij)

/-- If the canonical homology extension class of S at k→i→j is zero,
construct a splitting of coker δₖ,ᵢ→Hᵢ(S₂)→ker δᵢ,ⱼ in the original
abelian category. The maps come from native Ext exactness and the
native exact-sequence splitting constructor. -/
@[no_expose]
def homologyExtensionSplittingOfClassEqZero [HasExt.{e} C]
    (hS : S.ShortExact) (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j)
    (h : homologyExtensionClass hS k i j hki hij = 0) :
    (hS.homologyExtensionSequence k i j hki hij).Splitting :=
  splittingOfExtClassEqZero (hS.homologyExtensionSequence_shortExact k i j hki hij) h


/-- A splitting of the original short exact sequence of c-complexes makes
its canonical homology extension class zero, for any abelian C, Ext universe e
and actual arrows k→i→j. The section is the kernel inclusion followed by the
homology map of the source section; no exactness of the homology functor is assumed. -/
theorem homologyExtensionClass_eq_zero_of_splitting [HasExt.{e} C]
    (hS : S.ShortExact) (s : S.Splitting) (k i j : I)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyExtensionClass hS k i j hki hij = 0 := by
  let E : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let hE : E.ShortExact := hS.homologyExtensionSequence_shortExact k i j hki hij
  let σ : E.X₃ ⟶ E.X₂ :=
    kernel.ι (hS.δ i j hij) ≫ HomologicalComplex.homologyMap s.s i
  have hσ : σ ≫ E.g = 𝟙 E.X₃ := by
    apply (cancel_mono (kernel.ι (hS.δ i j hij))).1
    rw [Category.assoc, hS.homologyExtensionSequence_g_ι, Category.id_comp]
    change (kernel.ι (hS.δ i j hij) ≫ HomologicalComplex.homologyMap s.s i) ≫
      HomologicalComplex.homologyMap S.g i = kernel.ι (hS.δ i j hij)
    rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, s.s_g,
      HomologicalComplex.homologyMap_id, Category.comp_id]
  exact (extClass_eq_zero_iff_exists_section hE).2 ⟨σ, hσ⟩

end CategoryTheory.ShortComplex.ShortExact
