/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.TrivialBundleWithFiberOver
public import MathlibExt.CategoryTheory.TrivialBundleWithFiber
public import MathlibExt.CategoryTheory.FixedFiberGauge
public import MathlibExt.Topology.Category.TopCat.Subspace
public import MathlibExt.Topology.Category.TopCat.TrivialBundlePushoutComplement
public import MathlibExt.Topology.Category.TopCat.PushoutComplement
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Monoidal
public import MathlibExt.Topology.Category.TopCat.PreimageSubspacePullback

/-!
# Fixed-fiber local triviality and restriction to open subsets

A map is locally trivial at a point when an open neighborhood has a pullback product
presentation with the chosen fiber. Such presentations restrict along subset inclusions.
Pushout complements transport local trivializations under a closed-range hypothesis.
All categorical pullbacks used here exist in TopCat.
-/

@[expose] public section

universe u

open CategoryTheory Limits Topology

namespace TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-- An open neighborhood of the point admits a categorical pullback product presentation
of `p`. The chosen chart space is explicit; no values outside that neighborhood are part of
the datum. In particular, the fixed fiber may be empty on one open component even when the
ambient total space has points elsewhere. Native `Bundle.Trivialization` data give such a
presentation, while a reverse global trivialization may require a map from the total space
to the fiber. -/
def IsLocallyTrivialAt (p : E ⟶ B) (F : TopCat.{u}) (pt : B) : Prop :=
  ∃ U : Set B, IsOpen U ∧ pt ∈ U ∧
    Nonempty (CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl U))

/-- Restrict a fixed-fiber pullback presentation over a subset to any smaller subset. -/
noncomputable def trivialBundleWithFiberOverSubset {F : TopCat.{u}}
    {U V : Set B}
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl V))
    (hUV : U ⊆ V) :
    CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl U) :=
  { (h.baseChange (IsPullback.of_hasPullback h.p' (subspaceInclOfSubset hUV))) with
    sq := (subspaceInclOfSubset_comp hUV) ▸
      (h.baseChange (IsPullback.of_hasPullback h.p' (subspaceInclOfSubset hUV))).sq }

/-- The total object of a restricted chart is the actual pullback of the caller's chart
projection. Transporting the subset-inclusion equation changes only the pullback proposition. -/
@[simp]
theorem trivialBundleWithFiberOverSubset_total {F : TopCat.{u}} {U V : Set B}
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl V))
    (hUV : U ⊆ V) :
    (trivialBundleWithFiberOverSubset h hUV).E' =
      Limits.pullback h.p' (subspaceInclOfSubset hUV) := rfl

/-- The projection of a restricted chart is the native pullback projection to the smaller
base, with no equality transport on its data. -/
@[simp]
theorem trivialBundleWithFiberOverSubset_projection {F : TopCat.{u}} {U V : Set B}
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl V))
    (hUV : U ⊆ V) :
    (trivialBundleWithFiberOverSubset h hUV).p' =
      Limits.pullback.snd h.p' (subspaceInclOfSubset hUV) := rfl

/-- The map of a restricted chart to the ambient total space is the native pullback map
followed by the caller's chart map. -/
@[simp]
theorem trivialBundleWithFiberOverSubset_map {F : TopCat.{u}} {U V : Set B}
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl V))
    (hUV : U ⊆ V) :
    (trivialBundleWithFiberOverSubset h hUV).t =
      Limits.pullback.fst h.p' (subspaceInclOfSubset hUV) ≫ h.t := rfl

/-- The target subset of a native trivialization over `U` is homeomorphic to the
ordinary product of the base subtype with the unrestricted fiber. -/
def trivializationTargetProductHomeomorph (F : TopCat.{u}) (U : Set B) :
    ↥(U ×ˢ (Set.univ : Set F)) ≃ₜ (↥U × F) where
  toFun z := (⟨z.1.1, z.2.1⟩, z.1.2)
  invFun z := ⟨(z.1.1, z.2), z.1.2, Set.mem_univ _⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by cases z; rfl
  continuous_toFun := by
    have hfst : Continuous
        (fun z : ↥(U ×ˢ (Set.univ : Set F)) => (⟨z.1.1, z.2.1⟩ : ↥U)) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.2.1)
    have hsnd : Continuous (fun z : ↥(U ×ˢ (Set.univ : Set F)) => z.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact hfst.prodMk hsnd
  continuous_invFun := by
    have hprod : Continuous (fun z : ↥U × F => (z.1.1, z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hprod.subtype_mk (fun z => ⟨z.1.2, Set.mem_univ _⟩)

/-- Restrict a native trivialization to its exact source, obtaining a product chart
of the preimage of its open base. The forward base coordinate is the original projection. -/
noncomputable def trivializationPreimageHomeomorph {F : TopCat.{u}}
    (e : Bundle.Trivialization F p) :
    ↥(p ⁻¹' e.baseSet) ≃ₜ (↥e.baseSet × F) :=
  (Homeomorph.setCongr e.source_eq.symm).trans
    (e.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr e.target_eq).trans
        (trivializationTargetProductHomeomorph F e.baseSet)))

/-- The preimage chart induced by a native trivialization retains the original
projection to the ambient base. -/
@[simp]
theorem trivializationPreimageHomeomorph_fst {F : TopCat.{u}}
    (e : Bundle.Trivialization F p) (z : ↥(p ⁻¹' e.baseSet)) :
    (trivializationPreimageHomeomorph e z).1.1 = p z.1 := by
  change (e z.1).1 = p z.1
  exact e.proj_toFun z.1 (by rw [e.source_eq]; exact z.2)

/-- A native `Bundle.Trivialization F p` gives a categorical fixed-fiber presentation
over its open base. This direction requires no nonempty-fiber or fiber-bundle hypothesis. -/
noncomputable def trivialBundleWithFiberOverOfTrivialization {F : TopCat.{u}}
    (e : Bundle.Trivialization F p) :
    CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p
      (subspaceIncl e.baseSet) := by
  let q : TopCat.of ↥(p ⁻¹' e.baseSet) ⟶ TopCat.of ↥e.baseSet :=
    TopCat.subspaceMap p (fun _ hz => hz)
  let c : TopCat.of ↥(p ⁻¹' e.baseSet) ≅ TopCat.of (↥e.baseSet × F) :=
    TopCat.isoOfHomeo (trivializationPreimageHomeomorph e)
  have hc : c.hom ≫ TopCat.prodFst (X := TopCat.of ↥e.baseSet) (Y := F) = q := by
    apply TopCat.ext
    intro z
    apply Subtype.ext
    exact trivializationPreimageHomeomorph_fst e z
  let hProd : CategoryTheory.TrivialBundleWithFiber F
      (TopCat.prodFst (X := TopCat.of ↥e.baseSet) (Y := F)) :=
    { r := TopCat.prodSnd (X := TopCat.of ↥e.baseSet) (Y := F)
      isLimit := TopCat.prodBinaryFanIsLimit (TopCat.of ↥e.baseSet) F }
  exact
    { E' := TopCat.of ↥(p ⁻¹' e.baseSet)
      p' := q
      t := TopCat.subspaceIncl (p ⁻¹' e.baseSet)
      sq := (TopCat.isPullback_preimageSubspace p e.baseSet).flip
      trivial := CategoryTheory.TrivialBundleWithFiber.ofIso c hc hProd }

/-- A categorical product presentation of `p : E ⟶ B` gives a native trivialization on
the whole base. The homeomorphism is the canonical product chart of the given presentation. -/
noncomputable def trivializationOfTrivialBundleWithFiber {F : TopCat.{u}}
    (h : CategoryTheory.TrivialBundleWithFiber F p) : Bundle.Trivialization F p where
  toOpenPartialHomeomorph := (TopCat.homeoOfIso h.productIso).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by ext z; simp
  target_eq := by
    change (Set.univ : Set (B × F)) = Set.univ ×ˢ Set.univ
    ext z
    constructor
    · intro _
      exact ⟨Set.mem_univ _, Set.mem_univ _⟩
    · intro _
      exact Set.mem_univ _
  proj_toFun z _ := by
    change (h.productIso.hom z).1 = p z
    rw [h.productIso_hom]
    rfl

/-- The native chart of a categorical product presentation has the entire base as its
base set. -/
@[simp]
theorem trivializationOfTrivialBundleWithFiber_baseSet {F : TopCat.{u}}
    (h : CategoryTheory.TrivialBundleWithFiber F p) :
    (trivializationOfTrivialBundleWithFiber h).baseSet = Set.univ := rfl

/-- The native chart of a categorical product presentation uses its original projection
and original fiber coordinate. -/
@[simp]
theorem trivializationOfTrivialBundleWithFiber_apply {F : TopCat.{u}}
    (h : CategoryTheory.TrivialBundleWithFiber F p) (z : E) :
    trivializationOfTrivialBundleWithFiber h z = (p z, h.r z) := by
  change h.productIso.hom z = (p z, h.r z)
  rw [h.productIso_hom]
  rfl

/-- A fixed-fiber presentation over a nonempty open subset gives a native trivialization
of the ambient map. The premise `Nonempty (E → F)` supplies only the fiber-valued function
needed outside the chart by native `Bundle.Trivialization.domExtend`; a nonempty fiber
implies it. The base extension uses a point of the stated open subset. -/
noncomputable def trivializationOfTrivialBundleWithFiberOver {F : TopCat.{u}}
    [Nonempty (E → F)] {U : Set B}
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl U))
    (hU : IsOpen U) (hUne : U.Nonempty) : Bundle.Trivialization F p := by
  let q : TopCat.of (p ⁻¹' U) ⟶ TopCat.of U :=
    TopCat.subspaceMap p (fun _ hz => hz)
  let sq : IsPullback (subspaceIncl (p ⁻¹' U)) q p (subspaceIncl U) :=
    (TopCat.isPullback_preimageSubspace p U).flip
  let a : h.E' ≅ TopCat.of (p ⁻¹' U) := h.sq.isoIsPullback _ _ sq
  let d : CategoryTheory.TrivialBundleWithFiber F q :=
    CategoryTheory.TrivialBundleWithFiber.ofIso a.symm
      (h.sq.isoIsPullback_inv_snd _ _ sq) h.trivial
  let e : Bundle.Trivialization F q := trivializationOfTrivialBundleWithFiber d
  let e' : Bundle.Trivialization F (fun z : p ⁻¹' U => p z.1) :=
    e.codExtend hU hUne
  exact e'.domExtend (hU.preimage p.hom.continuous)

/-- The native trivialization obtained from a categorical presentation over an open
subset has exactly that subset as its base set. -/
@[simp]
theorem trivializationOfTrivialBundleWithFiberOver_baseSet {F : TopCat.{u}}
    [Nonempty (E → F)] {U : Set B}
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl U))
    (hU : IsOpen U) (hUne : U.Nonempty) :
    (trivializationOfTrivialBundleWithFiberOver h hU hUne).baseSet = U := by
  simp only [trivializationOfTrivialBundleWithFiberOver,
    Bundle.Trivialization.domExtend_baseSet, Bundle.Trivialization.codExtend_baseSet,
    trivializationOfTrivialBundleWithFiber_baseSet]
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩

/-- Every point in the open base of a native trivialization is locally trivial in
the categorical sense. A global fiber-valued map outside the chart is not an added premise. -/
theorem isLocallyTrivialAt_of_trivialization {F : TopCat.{u}}
    (e : Bundle.Trivialization F p) {pt : B} (hpt : pt ∈ e.baseSet) :
    IsLocallyTrivialAt p F pt :=
  ⟨e.baseSet, e.open_baseSet, hpt, ⟨trivialBundleWithFiberOverOfTrivialization e⟩⟩

/-- For a nonempty fiber, categorical local triviality at a point is equivalent to
the existence of a native trivialization whose base contains that point. The reverse
direction uses nonemptiness only to supply values outside the chart; the forward
direction from a native trivialization does not require it. -/
theorem isLocallyTrivialAt_iff_exists_trivialization {F : TopCat.{u}}
    [Nonempty F] {pt : B} :
    IsLocallyTrivialAt p F pt ↔ ∃ e : Bundle.Trivialization F p, pt ∈ e.baseSet := by
  constructor
  · rintro ⟨U, hU, hpt, ⟨h⟩⟩
    letI : Nonempty (E → F) := ⟨fun _ => Classical.choice ‹Nonempty F›⟩
    let e : Bundle.Trivialization F p :=
      trivializationOfTrivialBundleWithFiberOver h hU ⟨pt, hpt⟩
    have he : e.baseSet = U :=
      trivializationOfTrivialBundleWithFiberOver_baseSet h hU ⟨pt, hpt⟩
    exact ⟨e, he.symm ▸ hpt⟩
  · rintro ⟨e, hpt⟩
    exact isLocallyTrivialAt_of_trivialization e hpt

/-- A presentation over a larger subset gives local triviality at every point of an open
smaller subset. No existence assumption for the restriction pullback is necessary. -/
theorem isLocallyTrivialAt_of_open_subset {F : TopCat.{u}}
    {U V : Set B}
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl V))
    (hU : IsOpen U) {pt : B} (hpt : pt ∈ U) (hUV : U ⊆ V) :
    IsLocallyTrivialAt p F pt :=
   ⟨U, hU, hpt, ⟨trivialBundleWithFiberOverSubset h hUV⟩⟩

section Pushout

variable {X₁ X₂ X₃ X₄ E E₃ : TopCat.{u}}
variable {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
variable {p : E ⟶ X₄} {p₃ : E₃ ⟶ X₃} {e : E₃ ⟶ E}

/-- Transport a presentation across a pushout complement, then restrict to a smaller subset.
Only the range of `r` must be closed; neither injectivity nor a closed embedding is needed. -/
noncomputable def trivialBundleWithFiberOverSubsetOfPushoutComplement
    {F : TopCat.{u}} (sqBase : IsPushout t l r b) (hr : IsClosed (Set.range r.hom))
    (sqQ : IsPullback e p₃ p b)
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (subspaceIncl ((Set.range l.hom)ᶜ)))
    {U : Set X₄} (hU : U ⊆ (Set.range r.hom)ᶜ) :
    CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p (subspaceIncl U) :=
  trivialBundleWithFiberOverSubset
    (trivialBundleWithFiberOverPushoutComplement sqBase hr sqQ h) hU

/-- Every point of the complement of a closed pushout-leg range admits the transported
local trivialization. All required pullbacks are supplied by TopCat. -/
theorem isLocallyTrivialAt_of_isPushout_compl_range
    {F : TopCat.{u}} (sqBase : IsPushout t l r b) (hr : IsClosed (Set.range r.hom))
    (sqQ : IsPullback e p₃ p b)
    (h : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (subspaceIncl ((Set.range l.hom)ᶜ)))
    {pt : X₄} (hpt : pt ∈ (Set.range r.hom)ᶜ) : IsLocallyTrivialAt p F pt :=
  ⟨(Set.range r.hom)ᶜ, hr.isOpen_compl, hpt,
    ⟨trivialBundleWithFiberOverPushoutComplement sqBase hr sqQ h⟩⟩

end Pushout

end TopCat
