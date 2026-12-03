/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Topology.LocalAtTarget

/-!
# Basic lemmas on covering maps

This file collects topological facts about covering maps (`IsCoveringMap`):

* a homeomorphism is a covering map (`Homeomorph.isCoveringMap`, `IsHomeomorph.isCoveringMap`);
* the product of two covering maps, and the product of a finite family of covering maps, are
  covering maps (`IsCoveringMap.prodMap`, `IsCoveringMap.piMap`);
* if the base of a covering map is Hausdorff, so is its domain (`IsCoveringMap.t2Space`);
* a covering map is proper if and only if all its fibres are finite
  (`IsCoveringMap.isProperMap_iff_finite_preimage_singleton`);
* the fibres of a covering map with separable domain are countable
  (`IsCoveringMap.countable_preimage_singleton`);
* the range of a covering map is open and closed (`IsCoveringMap.isClopen_range`), so a covering
  map from a nonempty space to a preconnected space is surjective (`IsCoveringMap.surjective`);
* a covering map from a path-connected space to a simply connected space is injective
  (`IsCoveringMap.injective_of_simplyConnectedSpace`), hence a homeomorphism
  (`IsCoveringMap.isHomeomorph_of_pathConnectedSpace`); a covering map from a nonempty
  preconnected space to a simply connected, locally path-connected space is a homeomorphism
  (`IsCoveringMap.isHomeomorph_of_locallyPathConnectedSpace`);
* if the domain is locally connected, the restriction of a covering map to a connected component
  of its domain is a covering map, which is surjective when the base is preconnected
  (`IsCoveringMap.domRestrict_connectedComponent`,
  `IsCoveringMap.surjective_domRestrict_connectedComponent`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Appendix A (covering maps),
  Exercises A.75 and A.76 and Proposition A.79 (coverings of simply connected spaces), and
  Lemma 15.39 (restriction to a component).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology Function

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

/-! ### Homeomorphisms -/

/-- A homeomorphism `E ≃ₜ X` is a covering map. -/
theorem Homeomorph.isCoveringMap (e : E ≃ₜ X) : IsCoveringMap e := fun x =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ E).trans (e.trans (Homeomorph.Set.univ X).symm)).trans
        (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

/-- A homeomorphism, in the sense of `IsHomeomorph`, is a covering map. -/
theorem IsHomeomorph.isCoveringMap (hf : IsHomeomorph f) : IsCoveringMap f :=
  hf.homeomorph.isCoveringMap

/-! ### Products -/

namespace IsCoveringMap

/-- The product `Prod.map f₁ f₂ : E₁ × E₂ → X₁ × X₂` of two covering maps is a covering map. -/
theorem prodMap {E₁ E₂ X₁ X₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {f₁ : E₁ → X₁} {f₂ : E₂ → X₂}
    (h₁ : IsCoveringMap f₁) (h₂ : IsCoveringMap f₂) : IsCoveringMap (Prod.map f₁ f₂) := by
  rintro ⟨x₁, x₂⟩
  obtain ⟨_, U₁, hx₁, hU₁, hpre₁, H₁, hH₁⟩ := h₁ x₁
  obtain ⟨_, U₂, hx₂, hU₂, hpre₂, H₂, hH₂⟩ := h₂ x₂
  have hpre : Prod.map f₁ f₂ ⁻¹' (U₁ ×ˢ U₂) = (f₁ ⁻¹' U₁) ×ˢ (f₂ ⁻¹' U₂) := rfl
  let H : Prod.map f₁ f₂ ⁻¹' (U₁ ×ˢ U₂) ≃ₜ (U₁ ×ˢ U₂) × (f₁ ⁻¹' {x₁} × f₂ ⁻¹' {x₂}) :=
    { toFun z := (⟨((H₁ ⟨z.1.1, z.2.1⟩).1, (H₂ ⟨z.1.2, z.2.2⟩).1),
          (H₁ ⟨z.1.1, z.2.1⟩).1.2, (H₂ ⟨z.1.2, z.2.2⟩).1.2⟩,
        ((H₁ ⟨z.1.1, z.2.1⟩).2, (H₂ ⟨z.1.2, z.2.2⟩).2))
      invFun w := ⟨((H₁.symm (⟨w.1.1.1, w.1.2.1⟩, w.2.1)).1,
          (H₂.symm (⟨w.1.1.2, w.1.2.2⟩, w.2.2)).1),
          (H₁.symm (⟨w.1.1.1, w.1.2.1⟩, w.2.1)).2, (H₂.symm (⟨w.1.1.2, w.1.2.2⟩, w.2.2)).2⟩
      left_inv z := by simp
      right_inv w := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, U₁ ×ˢ U₂, ⟨hx₁, hx₂⟩, hU₁.prod hU₂, hpre ▸ hpre₁.prod hpre₂, H,
      fun z => Prod.ext (hH₁ _) (hH₂ _)⟩

/-- The product `(e i)ᵢ ↦ (f i (e i))ᵢ` of a finite family of covering maps `f i : E i → X i` is
a covering map. -/
theorem piMap {ι : Type*} [Finite ι] {E X : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, TopologicalSpace (X i)] {f : ∀ i, E i → X i} (hf : ∀ i, IsCoveringMap (f i)) :
    IsCoveringMap (Pi.map f) := by
  intro x
  choose _ U hxU hU hpre H hH using fun i => hf i (x i)
  have hpreEq : Pi.map f ⁻¹' univ.pi U = univ.pi fun i => f i ⁻¹' U i := by
    ext e; simp [Pi.map]
  let G : Pi.map f ⁻¹' univ.pi U ≃ₜ univ.pi U × ∀ i, f i ⁻¹' {x i} :=
    { toFun z := (⟨fun i => (H i ⟨z.1 i, z.2 i (mem_univ i)⟩).1,
          fun i _ => (H i ⟨z.1 i, z.2 i (mem_univ i)⟩).1.2⟩,
        fun i => (H i ⟨z.1 i, z.2 i (mem_univ i)⟩).2)
      invFun w := ⟨fun i => (H i |>.symm (⟨w.1.1 i, w.1.2 i (mem_univ i)⟩, w.2 i)).1,
          fun i _ => (H i |>.symm (⟨w.1.1 i, w.1.2 i (mem_univ i)⟩, w.2 i)).2⟩
      left_inv z := by ext i; simp
      right_inv w := by
        ext i
        · exact congrArg (fun p => (p.1 : X i)) ((H i).apply_symm_apply _)
        · exact congrArg (fun p => (p.2 : E i)) ((H i).apply_symm_apply _)
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
          (continuous_pi fun i => ?_)
        · exact continuous_subtype_val.comp ((H i).continuous.fst.comp
            (Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _))
        · exact (H i).continuous.snd.comp
            (Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact continuous_subtype_val.comp ((H i).symm.continuous.comp
          (Continuous.prodMk (Continuous.subtype_mk
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)) _)
            ((continuous_apply i).comp continuous_snd))) }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, univ.pi U, fun i _ => hxU i, isOpen_set_pi finite_univ fun i _ => hU i,
      hpreEq ▸ isOpen_set_pi finite_univ fun i _ => hpre i, G,
      fun z => funext fun i => hH i _⟩

/-! ### Separation, properness and countability -/

/-- If `f : E → X` is a covering map and `X` is Hausdorff, then `E` is Hausdorff. -/
theorem t2Space [T2Space X] (hf : IsCoveringMap f) : T2Space E := by
  refine t2Space_iff_disjoint_nhds.mpr fun e₁ e₂ hne => ?_
  by_cases h : f e₁ = f e₂
  · exact isSeparatedMap_iff_disjoint_nhds.mp hf.isSeparatedMap e₁ e₂ h hne
  · exact (hf.continuous.tendsto e₁).disjoint (disjoint_nhds_nhds.mpr h)
      (hf.continuous.tendsto e₂)

/-- A covering map `f : E → X` is a proper map if and only if every fibre `f ⁻¹' {x}` is
finite. -/
theorem isProperMap_iff_finite_preimage_singleton (hf : IsCoveringMap f) :
    IsProperMap f ↔ ∀ x : X, (f ⁻¹' {x}).Finite := by
  refine ⟨fun hp x => ?_, fun hfin => ?_⟩
  · have := (hf x).discreteTopology_fiber
    have := isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := x)))
    exact finite_coe_iff.mp (finite_of_compact_of_discrete)
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hf.continuous, ?_, fun x => (hfin x).isCompact⟩
  choose _ U hxU hU _ H hH using hf
  have hcover : TopologicalSpace.IsOpenCover fun x => (⟨U x, hU x⟩ : TopologicalSpace.Opens X) :=
    .of_sets hU (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hxU x⟩)
  refine hcover.isClosedMap_iff_restrictPreimage.mpr fun x => ?_
  have : Finite (f ⁻¹' {x}) := hfin x
  have heq : (U x).restrictPreimage f = Prod.fst ∘ H x := funext fun z => Subtype.ext (hH x z).symm
  change IsClosedMap ((U x).restrictPreimage f)
  rw [heq]
  exact (isProperMap_fst_of_compactSpace.comp (H x).isProperMap).isClosedMap

/-- If `f : E → X` is a covering map and `E` is separable, then every fibre of `f` is
countable. -/
theorem countable_preimage_singleton [TopologicalSpace.SeparableSpace E] (hf : IsCoveringMap f)
    (x : X) : (f ⁻¹' {x}).Countable := by
  obtain ⟨_, U, hxU, -, hfU, H, -⟩ := hf x
  -- the sheets over `U`, one for each point of the fibre, are open, nonempty and disjoint
  refine countable_coe_iff.mp (Pairwise.countable_of_isOpen_disjoint
    (s := fun i : f ⁻¹' {x} => Subtype.val '' (H ⁻¹' (univ ×ˢ {i}))) ?_ (fun i => ?_) fun i => ?_)
  · rintro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [Subtype.val_injective hab] at hb
    exact hij ((mem_singleton_iff.mp (mem_prod.mp ha).2).symm.trans
      (mem_singleton_iff.mp (mem_prod.mp hb).2))
  · exact hfU.isOpenMap_subtype_val _
      ((isOpen_univ.prod (isOpen_discrete {i})).preimage H.continuous)
  · exact ⟨_, H.symm (⟨x, hxU⟩, i), by simp, rfl⟩

/-- The range of a covering map is open and closed. -/
theorem isClopen_range (hf : IsCoveringMap f) : IsClopen (range f) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_), hf.isOpenMap.isOpen_range⟩
  obtain ⟨_, U, hxU, hU, -, H, -⟩ := hf x
  refine mem_of_superset (hU.mem_nhds hxU) fun y hy ⟨e, he⟩ => hx ⟨(H ⟨e, ?_⟩).2.1, (H _).2.2⟩
  change f e ∈ U
  rw [he]
  exact hy

/-- A covering map from a nonempty space to a preconnected space is surjective. -/
theorem surjective [Nonempty E] [PreconnectedSpace X] (hf : IsCoveringMap f) : Surjective f :=
  range_eq_univ.mp (hf.isClopen_range.eq_univ (range_nonempty f))

/-! ### Simply connected bases -/

/-- A covering map from a path-connected space to a simply connected space is injective. -/
theorem injective_of_simplyConnectedSpace [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hf : IsCoveringMap f) : Injective f := by
  intro a b hab
  let γ : Path a b := PathConnectedSpace.somePath a b
  let β : Path (f a) (f a) := (γ.map hf.continuous).cast rfl hab
  have hβ : β.toContinuousMap 0 = f a := β.source
  have hrefl : (Path.refl (f a)).toContinuousMap 0 = f a := (Path.refl _).source
  have hlift : hf.liftPath β.toContinuousMap a hβ = γ.toContinuousMap :=
    ((hf.eq_liftPath_iff' hβ).mpr ⟨rfl, γ.source⟩).symm
  have hlift_refl : hf.liftPath (Path.refl (f a)).toContinuousMap a hrefl =
      ContinuousMap.const _ a :=
    ((hf.eq_liftPath_iff' hrefl).mpr ⟨rfl, rfl⟩).symm
  have hend := hf.liftPath_apply_one_eq_of_homotopicRel
    (SimplyConnectedSpace.paths_homotopic β (Path.refl (f a))) a hβ hrefl
  rw [hlift, hlift_refl] at hend
  exact (γ.target.symm.trans hend).symm

/-- A covering map from a path-connected space to a simply connected space is a
homeomorphism. -/
theorem isHomeomorph_of_pathConnectedSpace [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hf : IsCoveringMap f) : IsHomeomorph f :=
  ⟨hf.continuous, hf.isOpenMap, hf.injective_of_simplyConnectedSpace, hf.surjective⟩

/-- A covering map `f : E → X` from a nonempty preconnected space to a simply connected, locally
path-connected space is a homeomorphism. -/
theorem isHomeomorph_of_locallyPathConnectedSpace [PreconnectedSpace E] [Nonempty E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hf : IsCoveringMap f) :
    IsHomeomorph f := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ :=
    hf.existsUnique_continuousMap_lifts (ContinuousMap.id X) (f e₀) e₀ rfl
  have hsf : ⇑s ∘ f = id :=
    hf.eq_of_comp_eq (s.continuous.comp hf.continuous) continuous_id
      (by rw [← Function.comp_assoc, hs]; rfl) e₀ (by simp [hs₀])
  exact isHomeomorph_iff_exists_inverse.mpr
    ⟨hf.continuous, s, congrFun hsf, congrFun hs, s.continuous⟩

/-! ### Restriction to a connected component -/

/-- Local structure of a covering map `f` near `x`, adapted to the connected component `C` of a
point `e` of a locally connected domain: an evenly covered set `U ∋ x` with its trivialization `H`
(whose fibre is `f ⁻¹' {x}`), and an open set `V` with `x ∈ V ⊆ U` such that each sheet of `H`
over `V` lies either inside `C` or outside it. -/
private theorem exists_sheets [LocallyConnectedSpace E] (hf : IsCoveringMap f) (e : E) (x : X) :
    ∃ (U : Set X) (H : f ⁻¹' U ≃ₜ U × f ⁻¹' {x}), x ∈ U ∧ DiscreteTopology (f ⁻¹' {x}) ∧
      (∀ z, ((H z).1 : X) = f z) ∧ ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
        ∀ (i : f ⁻¹' {x}) (u u' : U), (u : X) ∈ V → (u' : X) ∈ V →
          ((H.symm (u, i) : E) ∈ connectedComponent e ↔
            (H.symm (u', i) : E) ∈ connectedComponent e) := by
  obtain ⟨hdisc, U, hxU, hU, hpre, H, hH⟩ := hf x
  refine ⟨U, H, hxU, hdisc, hH, ?_⟩
  -- an open set `V ∋ x` inside `U` which is preconnected, unless the fibre over `x` is empty
  obtain ⟨V, hxV, hVo, hVU, hV⟩ : ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
      (IsPreconnected V ∨ IsEmpty (f ⁻¹' {x})) := by
    rcases isEmpty_or_nonempty (f ⁻¹' {x}) with hF | ⟨⟨e', he'⟩⟩
    · exact ⟨U, hxU, hU, subset_rfl, Or.inr hF⟩
    have he'U : e' ∈ f ⁻¹' U := by
      change f e' ∈ U
      rw [show f e' = x from he']
      exact hxU
    refine ⟨f '' connectedComponentIn (f ⁻¹' U) e', ⟨e', mem_connectedComponentIn he'U, he'⟩,
      hf.isOpenMap _ (hpre.connectedComponentIn), ?_,
      Or.inl ((isPreconnected_connectedComponentIn).image _ hf.continuous.continuousOn)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact connectedComponentIn_subset (f ⁻¹' U) e' hy
  refine ⟨V, hxV, hVo, hVU, fun i u u' hu hu' => ?_⟩
  rcases hV with hV | hF
  swap
  · exact isEmptyElim i
  -- `range φ` is preconnected, so it lies in the component of any of its points
  let φ : V → E := fun v => (H.symm (⟨v, hVU v.2⟩, i) : E)
  have hφ : Continuous φ := by fun_prop
  have := isPreconnected_iff_preconnectedSpace.mp hV
  have hconn : IsPreconnected (range φ) := isPreconnected_range hφ
  have h₁ : (H.symm (u, i) : E) ∈ range φ := ⟨⟨u, hu⟩, rfl⟩
  have h₂ : (H.symm (u', i) : E) ∈ range φ := ⟨⟨u', hu'⟩, rfl⟩
  have hsub := hconn.subset_connectedComponent h₁
  have hsub' := hconn.subset_connectedComponent h₂
  constructor <;> intro hC
  · rw [connectedComponent_eq hC]; exact hsub h₂
  · rw [connectedComponent_eq hC]; exact hsub' h₁

/-- Let `f : E → X` be a covering map with locally connected domain. Then the restriction of `f`
to any connected component of `E` is a covering map. -/
theorem domRestrict_connectedComponent [LocallyConnectedSpace E] (hf : IsCoveringMap f) (e : E) :
    IsCoveringMap ((connectedComponent e).domRestrict f) := by
  intro x
  obtain ⟨U, H, hxU, hdisc, hH, V, hxV, hVo, hVU, hkey⟩ := exists_sheets hf e x
  set C := connectedComponent e
  have hfc := hf.continuous
  have hHsymm : ∀ (u : U) (i : f ⁻¹' {x}), f (H.symm (u, i)) = u := fun u i => by
    rw [← hH, Homeomorph.apply_symm_apply]
  have hHsymmH : ∀ z : f ⁻¹' U, (H.symm (⟨f z, z.2⟩, (H z).2) : E) = z := fun z => by
    have : H z = (⟨f z, z.2⟩, (H z).2) := Prod.ext (Subtype.ext (hH z)) rfl
    rw [← this, Homeomorph.symm_apply_apply]
  let G : (C.domRestrict f) ⁻¹' V ≃ₜ V × {i : f ⁻¹' {x} // (H.symm (⟨x, hxU⟩, i) : E) ∈ C} :=
    { toFun c := (⟨f c.1, c.2⟩, ⟨(H ⟨c.1.1, hVU c.2⟩).2,
          (hkey _ _ _ (show f c.1 ∈ V from c.2) hxV).mp (by
            rw [hHsymmH ⟨c.1.1, hVU c.2⟩]; exact c.1.2)⟩)
      invFun w := ⟨⟨H.symm (⟨w.1, hVU w.1.2⟩, w.2.1), (hkey _ _ _ w.1.2 hxV).mpr w.2.2⟩, by
          change f (H.symm (⟨w.1, hVU w.1.2⟩, w.2.1)) ∈ V
          rw [hHsymm]; exact w.1.2⟩
      left_inv c := Subtype.ext (Subtype.ext (hHsymmH ⟨c.1.1, hVU c.2⟩))
      right_inv w := by
        refine Prod.ext (Subtype.ext (hHsymm _ _)) (Subtype.ext ?_)
        change (H ⟨H.symm (⟨w.1, hVU w.1.2⟩, w.2.1), _⟩).2 = w.2.1
        rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, V, hxV, hVo, hVo.preimage (hf.continuous.comp continuous_subtype_val), G,
      fun _ => rfl⟩

/-- Let `f : E → X` be a covering map with locally connected domain and preconnected base. Then
the restriction of `f` to any connected component of `E` is surjective. -/
theorem surjective_domRestrict_connectedComponent [LocallyConnectedSpace E] [PreconnectedSpace X]
    (hf : IsCoveringMap f) (e : E) : Surjective ((connectedComponent e).domRestrict f) :=
  have : Nonempty (connectedComponent e) := ⟨⟨e, mem_connectedComponent⟩⟩
  (hf.domRestrict_connectedComponent e).surjective

end IsCoveringMap
