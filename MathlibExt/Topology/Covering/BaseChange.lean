/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.LiftingCriterion
import Mathlib.Geometry.Manifold.ChartedSpace

/-! # Covering maps under continuous base change

We work on Mathlib's explicit pullback cone, whose points are pairs `(a,e)` satisfying
`f a = p e`. The categorical pullback projection is a covering as well. Transport always
means forward transport, from the chosen starting sheet to the endpoint of the lift.
-/

noncomputable section

open CategoryTheory Limits Set Topology Function
open scoped unitInterval

universe u

namespace IsCoveringMap.BaseChange

variable {A E X : TopCat.{u}} (f : A ⟶ X) (p : E ⟶ X)

private abbrev W := {z : A × E // f z.1 = p z.2}
private abbrev q := TopCat.pullbackFst f p

private abbrev marked (a : A) (e : p ⁻¹' {f a}) : (q f p) ⁻¹' {a} :=
  ⟨⟨(a, e.val), e.property.symm⟩, rfl⟩

/-- **The sheet over a point of a pullback is the original sheet over its image.**

For continuous maps $f:A\to X$ and $p:E\to X$, projection to the second coordinate identifies
homeomorphically the fiber of the induced projection over $a$ with $p^{-1}(f(a))$. No
connectedness or nonemptiness is needed. For a covering, this preserves the number of sheets
pointwise, including infinite and empty fibers.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Wx, printed p. 211, for preservation of sheet number by induced coverings.
The fiber homeomorphism for arbitrary continuous maps is derived here. -/
@[expose] public def fiberHomeomorph (a : A) :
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

/-- **Continuous pullback of a covering space.**

If $p:E\to X$ is a covering and $f:A\to X$ is continuous, the projection of the subspace of
pairs $(a,e)$ satisfying $f(a)=p(e)$ onto $A$ is a covering. Neither space is required to be
locally path-connected; the covering convention used here also permits empty fibers.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Wx, printed p. 211. The empty-fiber case follows here from the same graph
restriction argument. -/
public theorem covering (hp : IsCoveringMap p) : IsCoveringMap (TopCat.pullbackFst f p) := by
  let graph : Set (A × X) := {z | f z.1 = z.2}
  have h := (Homeomorph.refl A).isCoveringMap.prodMap hp
  exact (h.restrictPreimage graph).homeomorph_comp (graphEquiv f)

/-- **The categorical pullback projection of a covering is a covering.**

For a covering $p:E\to X$ and any continuous map $f:A\to X$, the first projection from
the chosen categorical pullback in topological spaces is a covering of $A$.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Wx, printed p. 211, for the subspace of pairs. This categorical formulation
uses Mathlib’s homeomorphism between the chosen pullback and that subspace. -/
public theorem covering_fst (hp : IsCoveringMap p) : IsCoveringMap (pullback.fst f p) :=
  (covering f p hp).comp_homeomorph (TopCat.homeoOfIso (TopCat.pullbackIsoProdSubtype f p))

variable (hp : IsCoveringMap p)

/-- **Transport in the pullback follows the image path.**

Under the canonical identification of the fibers, transport along a path class in the new
base is forward transport in the original covering along its image. This identifies the
actual ending sheet for each chosen starting sheet, not only the sizes of the fibers.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Wx, printed p. 211, for the induced covering. The forward transport formula
is derived here from path lifting. -/
public theorem fiberHomeomorph_monodromy {a b : A} (γ : Path.Homotopic.Quotient a b)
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
/-- **The covering subgroup after base change is a subgroup preimage.**

Mark $a$ in the new base and a lift $e$ of $f(a)$ in the original cover. The subgroup of
$\pi_1(A,a)$ coming from the pullback marked at $(a,e)$ is the preimage under $f_*$ of the
original covering subgroup marked at $e$. The total space of the pullback need not be connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 15, printed p. 80, poses the kernel calculation for
a subspace of the base of a simply connected cover. The subgroup preimage for an arbitrary
base map and covering is derived here from transport. -/
public theorem range_eq_comap (a : A) (e : p ⁻¹' {f a}) :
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
/-- **The marked path component of an induced covering.**

Over a locally path-connected new base, restriction of the induced covering to the path
component of a chosen lift is again a covering. Over a path-connected new base that component
surjects onto the base. Other components may exist even if the original total space is connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 15, printed p. 80, for the restricted component of a
simply connected covering over a subspace. The general base-change statement is derived here. -/
public theorem component_covering [LocallyPathConnectedSpace A] (z : (TopCat.pullbackCone f p).pt) :
    IsCoveringMap ((TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))) ∧
      (PathConnectedSpace A → Surjective fun v : pathComponent z ↦
        (TopCat.pullbackFst f p) v.val) := by
  have hc := covering f p hp
  let ch (v : W f p) := (hc.isLocalHomeomorph v).choose
  let : ChartedSpace A (W f p) :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := fun v ↦ (hc.isLocalHomeomorph v).choose_spec.1
      chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace (TopCat.pullbackCone f p).pt :=
    ChartedSpace.locallyPathConnectedSpace A (W f p)
  refine ⟨?_, fun _ ↦ hc.comp_subtypeVal_pathComponent_surjective z⟩
  change IsCoveringMap ((pathComponent z).domRestrict (q f p))
  rw [pathComponent_eq_connectedComponent]
  have : LocallyPathConnectedSpace (W f p) := ChartedSpace.locallyPathConnectedSpace A (W f p)
  exact hc.domRestrict_connectedComponent z

include hp in
/-- **The kernel classified by a component of a pulled-back simply connected cover.**

For a simply connected covering space over $X$, pull it back along $f:A\to X$ and mark
$(a,e)$ in the pullback. The image of the fundamental group of its path component in
$\pi_1(A,a)$ is exactly the kernel of $f_*$. Injectivity of $f_*$ is not required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 15, printed p. 80, poses the kernel result for a
path-connected, locally path-connected subspace. The statement for arbitrary continuous
base maps is derived here. -/
public theorem component_range_eq_kernel [SimplyConnectedSpace E] (a : A) (e : p ⁻¹' {f a}) :
    let z : (TopCat.pullbackCone f p).pt := ⟨(a, e.val), e.property.symm⟩
    let g := (TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))
    (FundamentalGroup.mapOfEq g (x := (⟨z, mem_pathComponent_self _⟩ : pathComponent z))
      (y := a) rfl).range = (FundamentalGroup.map f.hom a).ker := by
  refine (component_image (q f p).hom (marked f p a e).val (y := a) rfl).trans ?_
  rw [range_eq_comap f p hp a e]
  have h : (FundamentalGroup.mapOfEq p.hom e.property).range = ⊥ :=
    MonoidHom.range_eq_bot_iff.mpr (by ext g; rw [Subsingleton.elim g 1]; simp)
  rw [h]; rfl

include hp in
/-- **When an induced covering admits a section through a prescribed lift.**

Over a path-connected, locally path-connected new base, a section through $(a,e)$ exists
exactly when $f_*$ takes the whole based fundamental group into the original covering
subgroup marked at $e$. This is a marked section, not a choice of unrelated points in the fibers.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorems 41.Wx and 41.Tx, printed p. 211, for the induced covering and the lifting
criterion. The marked-section formulation is derived here, allowing disconnected total spaces. -/
public theorem exists_section_iff [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (a : A) (e : p ⁻¹' {f a}) :
    (∃ s : C(A, (TopCat.pullbackCone f p).pt), (∀ t, TopCat.pullbackFst f p (s t) = t) ∧
      s a = ⟨(a, e.val), e.property.symm⟩) ↔
      (FundamentalGroup.map f.hom a).range ≤ (FundamentalGroup.mapOfEq p.hom e.property).range := by
  refine Iff.trans ?_ (hp.exists_lift_iff_range_map_le (f := f.hom) (a₀ := a) (e₀ := e.val)
    e.property)
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨(TopCat.pullbackSnd f p).hom.comp s, congrArg (fun z : W f p ↦ z.val.2) he,
      funext fun t ↦ (s t).property.symm.trans (congrArg f (hs t))⟩
  · rintro ⟨l, hl, hw⟩
    refine ⟨⟨fun t ↦ ⟨(t, l t), (congrFun hw t).symm⟩,
      (continuous_id.prodMk l.continuous).subtype_mk _⟩,
      fun _ ↦ rfl, Subtype.ext (Prod.ext rfl hl)⟩

end IsCoveringMap.BaseChange
