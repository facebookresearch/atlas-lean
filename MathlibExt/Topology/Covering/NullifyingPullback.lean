/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.NullAspherical
public import MathlibExt.Topology.Covering.NumberOfSheets
import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # The connected cover that kills a map

Private pullback calculations are adapted from `Topology/Covering/BaseChange.lean`
(ATLAS #43438). No new public version of the pullback or its kernel is introduced.
-/

noncomputable section

open CategoryTheory Limits Set Topology Function
open scoped unitInterval

universe u

namespace NullifyingCover
namespace Pullback

variable {A E X : TopCat.{u}} (f : A ⟶ X) (p : E ⟶ X)

private abbrev W := {z : A × E // f z.1 = p z.2}
private abbrev q := TopCat.pullbackFst f p

private abbrev marked (a : A) (e : p ⁻¹' {f a}) : (q f p) ⁻¹' {a} :=
  ⟨⟨(a, e.val), e.property.symm⟩, rfl⟩

private def fiberHomeomorph (a : A) :
    ((TopCat.pullbackFst f p) ⁻¹' {a}) ≃ₜ (p ⁻¹' {f a}) where
  toFun z := ⟨z.val.val.2, z.val.property.symm.trans (congrArg f z.property)⟩
  invFun e := ⟨⟨(a, e.val), e.property.symm⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨v, e⟩, hv⟩, h⟩
    change v = a at h
    subst v
    rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_subtype_val

private def graphEquiv : {z : A × X // f z.1 = z.2} ≃ₜ A where
  toFun z := z.val.1
  invFun a := ⟨(a, f a), rfl⟩
  left_inv := by rintro ⟨⟨a, x⟩, h⟩; exact Subtype.ext (Prod.ext rfl h)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; exact continuous_id.prodMk f.hom.continuous

private theorem covering (hp : IsCoveringMap p) : IsCoveringMap (TopCat.pullbackFst f p) := by
  let graph : Set (A × X) := {z | f z.1 = z.2}
  have h := (Homeomorph.refl A).isCoveringMap.prodMap hp
  exact (h.restrictPreimage graph).homeomorph_comp (graphEquiv f)

variable (hp : IsCoveringMap p)

private theorem fiberHomeomorph_monodromy {a b : A} (γ : Path.Homotopic.Quotient a b)
    (z : (TopCat.pullbackFst f p) ⁻¹' {a}) :
    fiberHomeomorph f p b ((covering f p hp).monodromy γ z) =
      hp.monodromy (γ.map f.hom) (fiberHomeomorph f p a z) := by
  obtain ⟨r⟩ := γ
  let e := fiberHomeomorph f p a z
  let s := r.map f.hom.continuous
  let l := hp.liftPath s.toContinuousMap e.val (s.source.trans e.property.symm)
  have hl (t : I) : p (l t) = f (r t) := congrFun (hp.liftPath_lifts ..) t
  let g : C(I, W f p) := ⟨fun t ↦ ⟨(r t, l t), (hl t).symm⟩,
    (r.continuous.prodMk l.continuous).subtype_mk _⟩
  have h₀ : g 0 = z.val := by
    apply Subtype.ext
    exact Prod.ext (r.source.trans z.property.symm) (hp.liftPath_zero ..)
  have h₁ := (covering f p hp).monodromy_eq_apply_one (γ := r) (e := z) (Γ := g) rfl h₀
  apply Subtype.ext
  change ((↑((covering f p hp).monodromy (.mk r) z) : W f p).val).2 = (hp.monodromy (.mk s) e).val
  rw [h₁]
  exact (hp.monodromy_eq_apply_one (γ := s) (e := e) (Γ := l) (hp.liftPath_lifts ..)
    (hp.liftPath_zero ..)).symm

include hp in
private theorem range_eq_comap (a : A) (e : p ⁻¹' {f a}) :
    (FundamentalGroup.mapOfEq (TopCat.pullbackFst f p).hom
      (x := (⟨(a, e.val), e.property.symm⟩ : (TopCat.pullbackCone f p).pt)) (y := a) rfl).range =
      (FundamentalGroup.mapOfEq p.hom e.property).range.comap (FundamentalGroup.map f.hom a) := by
  ext γ
  have h := (covering f p hp).mem_range_mapOfEq_iff_monodromy_eq (marked f p a e) γ
  have k := hp.mem_range_mapOfEq_iff_monodromy_eq e ((FundamentalGroup.map f.hom a) γ)
  refine h.trans (Iff.trans ?_ k.symm)
  refine (fiberHomeomorph f p a).injective.eq_iff.symm.trans ?_
  rw [fiberHomeomorph_monodromy f p hp]
  rfl

private abbrev overComponent {V Y : Type*} [TopologicalSpace V] [TopologicalSpace Y]
    (g : C(V, Y)) (z : V) := g.comp (ContinuousMap.subtypeVal (pathComponent z))

private abbrev inside {V : Type*} [TopologicalSpace V] (z : V) : pathComponent z :=
  ⟨z, mem_pathComponent_self _⟩

private lemma component_image {V Y : Type*} [TopologicalSpace V] [TopologicalSpace Y]
    (g : C(V, Y)) (z : V) {y : Y} (h : g z = y) :
    (FundamentalGroup.mapOfEq (overComponent g z) (x := inside z) h).range =
      (FundamentalGroup.mapOfEq g h).range := by
  let inc := ContinuousMap.subtypeVal (pathComponent z)
  ext γ
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨FundamentalGroup.map inc (inside z) v, ?_⟩
    erw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply, CategoryTheory.End.ext_iff]
    change ((v.asHom.map inc).map g).cast _ _ = (v.asHom.map (overComponent g z)).cast _ _
    rw [← Path.Homotopic.Quotient.map_comp]
  · rintro ⟨v, rfl⟩
    obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective v.asHom
    have hpath (t : I) : r t ∈ pathComponent z :=
      ⟨(r.truncate 0 t).cast (by simp [min_eq_left t.property.1]) (by simp)⟩
    let d : Path (inside z) (inside z) :=
      ⟨⟨fun t ↦ ⟨r t, hpath t⟩, r.continuous.subtype_mk _⟩, Subtype.ext r.source,
        Subtype.ext r.target⟩
    refine ⟨FundamentalGroup.fromPath (.mk d), ?_⟩
    erw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply, CategoryTheory.End.ext_iff]
    change ((Path.Homotopic.Quotient.mk d).map (overComponent g z)).cast _ _ =
      (v.asHom.map g).cast _ _
    rw [← hr, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    rfl

include hp in
private theorem component_covering [LocallyPathConnectedSpace A] (z :
    (TopCat.pullbackCone f p).pt) :
    IsCoveringMap ((TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))) ∧
      (PathConnectedSpace A → Surjective fun v : pathComponent z ↦
        (TopCat.pullbackFst f p) v.val) := by
  have hc := covering f p hp
  have : LocallyPathConnectedSpace (TopCat.pullbackCone f p).pt := hc.locallyPathConnectedSpace
  refine ⟨?_, fun _ ↦ hc.comp_subtypeVal_pathComponent_surjective z⟩
  change IsCoveringMap ((pathComponent z).domRestrict (q f p))
  rw [pathComponent_eq_connectedComponent]
  have : LocallyPathConnectedSpace (W f p) := hc.locallyPathConnectedSpace
  exact hc.domRestrict_connectedComponent z

include hp in
private theorem component_range_eq_kernel [SimplyConnectedSpace E] (a : A) (e : p ⁻¹' {f a}) :
    let z : (TopCat.pullbackCone f p).pt := ⟨(a, e.val), e.property.symm⟩
    let g := (TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))
    (FundamentalGroup.mapOfEq g (x := (⟨z, mem_pathComponent_self _⟩ : pathComponent z))
      (y := a) rfl).range = (FundamentalGroup.map f.hom a).ker := by
  refine (component_image (q f p).hom (marked f p a e).val (y := a) rfl).trans ?_
  rw [range_eq_comap f p hp a e]
  have h : (FundamentalGroup.mapOfEq p.hom e.property).range = ⊥ :=
    MonoidHom.range_eq_bot_iff.mpr (by ext g; rw [Subsingleton.elim g 1]; simp)
  rw [h]; rfl

end Pullback

variable {A E Y : TopCat.{u}} (p : E ⟶ Y) (hp : IsCoveringMap p) (f : A ⟶ Y) (a : A)
variable [ContractibleSpace E] [LocallyPathConnectedSpace A]

include hp in
private lemma sub_iff {V : TopCat.{u}} [PathConnectedSpace V] (r : V ⟶ A)
    (hr : IsCoveringMap r) (v : r ⁻¹' {a}) (e : p ⁻¹' {f a}) :
    (f.hom.comp r.hom).Nullhomotopic ↔
      (FundamentalGroup.mapOfEq r.hom v.2).range ≤ (FundamentalGroup.map f.hom a).ker := by
  obtain ⟨z, hz⟩ := v; change r z = a at hz; subst a
  have : LocallyPathConnectedSpace V := hr.locallyPathConnectedSpace
  rw [null_iff p.hom hp (f.hom.comp r.hom) z e, FundamentalGroup.mapOfEq_rfl]
  have cm (γ : FundamentalGroup V z) : FundamentalGroup.map (f.hom.comp r.hom) z γ =
      FundamentalGroup.map f.hom (r z) (FundamentalGroup.map r.hom z γ) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp (p := γ.asHom) (f := r.hom) (g := f.hom)
  constructor
  · rintro k _ ⟨γ, rfl⟩
    exact (cm γ).symm.trans (DFunLike.congr_fun k γ)
  · intro h; apply MonoidHom.ext; intro γ; exact (cm γ).trans (h ⟨γ, rfl⟩)

include hp in
/-- **The least connected covering that makes a map nullhomotopic.**
For a map of a locally path-connected space into a space with a contractible cover,
choose a source point and a lift of its image. The path component of that pair in the
pulled-back cover kills the map; it covers the component of the marked source point,
not necessarily other components. Its marked fiber is in bijection with the image of the
induced fundamental-group map. A pointed path-connected cover kills the map if and only
if it admits a unique map to this component over the base preserving the chosen lift.

Source: Derived here, using Propositions 1.32–1.33, pp. 61–62, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem least (e : p ⁻¹' {f a}) :
    let z : (TopCat.pullbackCone f p).pt := ⟨(a, e.val), e.property.symm⟩
    let q := (TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))
    let u : pathComponent z := ⟨z, mem_pathComponent_self _⟩
    IsCoveringMap q ∧ (f.hom.comp q).Nullhomotopic ∧
      Nonempty ((q ⁻¹' {a}) ≃ (FundamentalGroup.map f.hom a).range) ∧
      ∀ (V : TopCat.{u}) [PathConnectedSpace V] (r : V ⟶ A), IsCoveringMap r →
        ∀ v : r ⁻¹' {a}, (f.hom.comp r.hom).Nullhomotopic ↔
          ∃! k : C(V, pathComponent z), k v = u ∧ q ∘ k = r := by
  intro z q u
  have pc : PathConnectedSpace (pathComponent z) := isPathConnected_iff_pathConnectedSpace.mp
    isPathConnected_pathComponent
  let hq := (Pullback.component_covering f p hp z).1
  have hk : (FundamentalGroup.mapOfEq q (x := u) (y := a) rfl).range =
      (FundamentalGroup.map f.hom a).ker := Pullback.component_range_eq_kernel f p hp a e
  let pt : q ⁻¹' {a} := ⟨u, rfl⟩
  let g : TopCat.of (pathComponent z) ⟶ A := TopCat.ofHom q
  have nul := (sub_iff p hp f a g hq pt e).mpr hk.le
  refine ⟨hq, nul, ⟨(hq.quotientRangeEquivFiber pt).symm.trans
    ((Subgroup.quotientEquivOfEq hk).trans (QuotientGroup.quotientKerEquivRange _).toEquiv)⟩, ?_⟩
  intro V _ r hr v
  have : LocallyPathConnectedSpace V := hr.locallyPathConnectedSpace
  constructor
  · intro hn
    have hl : (FundamentalGroup.map r.hom v.val).range ≤
        (FundamentalGroup.mapOfEq q (x := u) (y := r v.val) v.2.symm).range := by
      obtain ⟨w, hw⟩ := v; change r w = a at hw; subst a
      have h := (sub_iff p hp f (r w) r hr ⟨w, rfl⟩ e).mp hn
      rwa [hk, ← FundamentalGroup.mapOfEq_rfl r.hom w]
    exact hq.existsUnique_continuousMap_lifts_of_range_le (f := r.hom) v.2.symm hl
  · rintro ⟨k, ⟨_, he⟩, _⟩
    have eq : q.comp k = r.hom := ContinuousMap.ext (congrFun he)
    have hn : (f.hom.comp (q.comp k)).Nullhomotopic := nul.comp_left k
    rwa [eq] at hn

include hp in
/-- **The image order divides the degree of every connected nullifying cover.**
When a map becomes null on a pointed path-connected cover of its locally path-connected
source and the target has a contractible cover, the order of the image on fundamental
groups divides the sheet number. Infinite cardinalities here have natural value zero.

Source: Derived here, using Proposition 1.32, p. 61, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem image_dvd (e : p ⁻¹' {f a}) {V : TopCat.{u}} [PathConnectedSpace V] (r : V ⟶ A)
    (hr : IsCoveringMap r) (v : r ⁻¹' {a}) (hn : (f.hom.comp r.hom).Nullhomotopic) :
    Nat.card (FundamentalGroup.map f.hom a).range ∣ Nat.card (r ⁻¹' {a}) := by
  have h := (sub_iff p hp f a r hr v e).mp hn
  exact (Subgroup.index_ker (FundamentalGroup.map f.hom a)) ▸
    (hr.natCard_fiber_eq_index v).symm ▸ Subgroup.index_dvd_of_le h

include hp in
/-- **A finite cover kills a map exactly when its fundamental-group image is finite.**
For a map from a path-connected, locally path-connected space into the base of a
contractible covering, some surjective path-connected covering with finite fiber over the
marked point makes the map nullhomotopic if and only if the image of the induced
fundamental-group map is finite.

Source: Derived here, using Propositions 1.32–1.33, pp. 61–62, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem finite_iff [PathConnectedSpace A] (e : p ⁻¹' {f a}) :
    (∃ (V : TopCat.{u}) (_ : PathConnectedSpace V) (r : V ⟶ A), IsCoveringMap r ∧
      Surjective r ∧ Finite (r ⁻¹' {a}) ∧ (f.hom.comp r.hom).Nullhomotopic) ↔
      Finite (FundamentalGroup.map f.hom a).range := by
  constructor
  · rintro ⟨V, pc, r, hr, sur, fin, hn⟩
    obtain ⟨v, hv⟩ := sur a
    have : Nonempty (r ⁻¹' {a}) := ⟨⟨v, hv⟩⟩
    have pos := Nat.card_pos (α := r ⁻¹' {a})
    have d := image_dvd p hp f a e r hr ⟨v, hv⟩ hn
    exact (Nat.card_pos_iff.mp (Nat.pos_of_dvd_of_pos d pos)).2
  · intro fin
    let z : (TopCat.pullbackCone f p).pt := ⟨(a, e.val), e.2.symm⟩
    let V := TopCat.of (pathComponent z)
    let q := (TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))
    obtain ⟨cov, hn, ⟨eq⟩, _⟩ := least p hp f a e
    exact ⟨V, isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent,
      TopCat.ofHom q, cov, (Pullback.component_covering f p hp z).2 inferInstance,
      Finite.of_equiv _ eq.symm, hn⟩

end NullifyingCover
end
