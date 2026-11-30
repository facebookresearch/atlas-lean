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
  let g : S.X₂.homology i ⟶ kernel (hS.δ i j hij) :=
    (hS.homologyExtensionSequence k i j hki hij).g
  let ι : kernel (hS.δ i j hij) ⟶ S.X₃.homology i := kernel.ι (hS.δ i j hij)
  have hg : g ≫ ι = HomologicalComplex.homologyMap S.g i :=
    hS.homologyExtensionSequence_g_ι k i j hki hij
  change l ≫ g = u ↔ l ≫ HomologicalComplex.homologyMap S.g i = u ≫ ι
  constructor
  · intro h
    calc
      l ≫ HomologicalComplex.homologyMap S.g i = l ≫ (g ≫ ι) :=
        congrArg (fun f => l ≫ f) hg.symm
      _ = (l ≫ g) ≫ ι := (Category.assoc _ _ _).symm
      _ = u ≫ ι := congrArg (fun f => f ≫ ι) h
  · intro h
    have hι : Mono ι := by dsimp only [ι]; infer_instance
    apply (@cancel_mono C _ _ _ _ ι hι _ _).1
    calc
      (l ≫ g) ≫ ι = l ≫ (g ≫ ι) := Category.assoc _ _ _
      _ = l ≫ HomologicalComplex.homologyMap S.g i :=
        congrArg (fun f => l ≫ f) hg
      _ = u ≫ ι := h

/-- For S short exact in abelian C and k→i→j, a map r:Hᵢ(S₂)→A
extends v:coker δₖ,ᵢ→A through the first extension arrow exactly when
Hᵢ(S.f)≫r=π≫v. The cokernel quotient is epic, and all maps are
the canonical homology maps of the original sequence. -/
theorem homologyExtension_extension_eq_iff (hS : S.ShortExact)
    (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) {A : C}
    (r : S.X₂.homology i ⟶ A) (v : cokernel (hS.δ k i hki) ⟶ A) :
    (hS.homologyExtensionSequence k i j hki hij).f ≫ r = v ↔
      HomologicalComplex.homologyMap S.f i ≫ r = cokernel.π (hS.δ k i hki) ≫ v := by
  let f : cokernel (hS.δ k i hki) ⟶ S.X₂.homology i :=
    (hS.homologyExtensionSequence k i j hki hij).f
  let π : S.X₁.homology i ⟶ cokernel (hS.δ k i hki) := cokernel.π (hS.δ k i hki)
  have hf : π ≫ f = HomologicalComplex.homologyMap S.f i :=
    hS.homologyExtensionSequence_π_f k i j hki hij
  change f ≫ r = v ↔ HomologicalComplex.homologyMap S.f i ≫ r = π ≫ v
  constructor
  · intro h
    calc
      HomologicalComplex.homologyMap S.f i ≫ r = (π ≫ f) ≫ r :=
        congrArg (fun g => g ≫ r) hf.symm
      _ = π ≫ (f ≫ r) := Category.assoc _ _ _
      _ = π ≫ v := congrArg (fun g => π ≫ g) h
  · intro h
    have hπ : Epi π := by dsimp only [π]; infer_instance
    apply (@cancel_epi C _ _ _ _ π hπ _ _).1
    calc
      π ≫ (f ≫ r) = (π ≫ f) ≫ r := (Category.assoc _ _ _).symm
      _ = HomologicalComplex.homologyMap S.f i ≫ r :=
        congrArg (fun g => g ≫ r) hf
      _ = π ≫ v := h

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
  let H : HomologicalComplex C c ⥤ C := HomologicalComplex.homologyFunctor C c i
  let ι : kernel (hS.δ i j hij) ⟶ S.X₃.homology i := kernel.ι (hS.δ i j hij)
  let g : S.X₂.homology i ⟶ kernel (hS.δ i j hij) := E.g
  let σ : kernel (hS.δ i j hij) ⟶ S.X₂.homology i := ι ≫ H.map s.s
  have hg : g ≫ ι = H.map S.g := hS.homologyExtensionSequence_g_ι k i j hki hij
  have hs : H.map s.s ≫ H.map S.g = 𝟙 (H.obj S.X₃) :=
    (H.map_comp s.s S.g).symm.trans
      ((congrArg H.map s.s_g).trans (H.map_id S.X₃))
  have hσ : σ ≫ g = 𝟙 (kernel (hS.δ i j hij)) := by
    have hι : Mono ι := by dsimp only [ι]; infer_instance
    apply (@cancel_mono C _ _ _ _ ι hι _ _).1
    calc
      (σ ≫ g) ≫ ι = σ ≫ (g ≫ ι) := Category.assoc _ _ _
      _ = σ ≫ H.map S.g := congrArg (fun f => σ ≫ f) hg
      _ = ι ≫ (H.map s.s ≫ H.map S.g) := Category.assoc _ _ _
      _ = ι ≫ 𝟙 (H.obj S.X₃) := congrArg (fun f => ι ≫ f) hs
      _ = ι := Category.comp_id _
      _ = 𝟙 (kernel (hS.δ i j hij)) ≫ ι := (Category.id_comp _).symm
  exact (extClass_eq_zero_iff_exists_section hE).2 ⟨σ, hσ⟩

end CategoryTheory.ShortComplex.ShortExact
