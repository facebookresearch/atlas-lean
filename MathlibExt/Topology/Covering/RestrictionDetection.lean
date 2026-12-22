/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.BasedIsomorphism
public import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality

/-! # Detecting covers on a subspace surjective on the fundamental group

We restrict an actual covering to the full inverse image of a subspace. Surjectivity on the
fundamental group at one mark is the input, not a conclusion about CW skeleta. In particular,
different lifts are retained even when projection to the subspace is many-to-one.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Exercise 32, printed p. 82: connected CW complexes with each open cell
  upstairs projecting homeomorphically onto a cell downstairs. For the motivating surjection
  from a CW one-skeleton, see §1.1, Exercise 18(b), printed p. 39.
-/

noncomputable section

namespace CoverRestriction

open CategoryTheory Set Function Topology FundamentalGroup
open scoped unitInterval

variable {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
  {p : E → X} {q : F → X} {A : Set X} (a : A)
  (hs : Surjective (map (ContinuousMap.subtypeVal A) a))
  (hp : IsCoveringMap p) (hq : IsCoveringMap q)

private abbrev inc (A : Set X) := ContinuousMap.subtypeVal A
private abbrev proj (A : Set X) {E : Type*} (p : E → X) := A.restrictPreimage p

include hs in
private lemma full [PathConnectedSpace A] (b c : A) (γ : Path.Homotopic.Quotient b.val c.val) :
    ∃ β : Path.Homotopic.Quotient b c, β.map (inc A) = γ := by
  let K := FundamentalGroupoid.map (inc A)
  let J (v : A) : FundamentalGroupoid.mk a ≅ FundamentalGroupoid.mk v :=
    (Groupoid.isoEquivHom ..).symm (.mk (PathConnectedSpace.somePath a v))
  let k : K.obj (.mk b) ⟶ K.obj (.mk c) := γ
  let δ := (K.mapIso (J b)).hom ≫ k ≫ (K.mapIso (J c)).inv
  obtain ⟨w, hw⟩ := hs (FundamentalGroup.fromArrow δ)
  have h : K.map w.asHom = δ := congrArg CategoryTheory.End.asHom hw
  refine ⟨(J b).inv ≫ w.asHom ≫ (J c).hom, ?_⟩
  change K.map ((J b).inv ≫ w.asHom ≫ (J c).hom) = k
  simp [h, δ, Category.assoc]

private abbrev mark {a : A} (e : p ⁻¹' {a.val}) : (proj A p) ⁻¹' {a} :=
  ⟨⟨e.val, by
    change p e.val ∈ A
    rw [show p e.val = a.val from e.property]; exact a.property⟩, Subtype.ext e.property⟩

private lemma mono {b c : A} (γ : Path.Homotopic.Quotient b c) (e : p ⁻¹' {b.val}) :
    ((hp.restrictPreimage A).monodromy γ (mark e)).val.val =
      (hp.monodromy (γ.map (inc A)) e).val := by
  obtain ⟨r⟩ := γ
  let hr := hp.restrictPreimage A
  let v := (mark e).val
  have h₀ : r 0 = proj A p v := r.source.trans (mark e).property.symm
  let l := hr.liftPath r.toContinuousMap v h₀
  let l' : C(I, E) := (ContinuousMap.subtypeVal (p ⁻¹' A)).comp l
  have hl : p ∘ l' = (r.map continuous_subtype_val) := funext fun t ↦
    congrArg Subtype.val (congrFun (hr.liftPath_lifts r.toContinuousMap v h₀) t)
  have hz : l' 0 = e.val := congrArg Subtype.val (hr.liftPath_zero r.toContinuousMap v h₀)
  exact (hp.monodromy_eq_apply_one (γ := r.map continuous_subtype_val) (e := e) (Γ := l')
    hl hz).symm

include hs hp in
/-- **The full preimage of a subspace carrying all loop classes is path-connected.**

Let $p:E\to X$ be a covering of a connected space with path-connected total space. Suppose
$A\subseteq X$ is path-connected and its inclusion induces a surjection on the fundamental
group at one chosen point of $A$. Then the full inverse image $p^{-1}(A)$ is path-connected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 32, printed p. 82, for connected CW covers whose open cells project
homeomorphically onto base cells. The full-preimage criterion under an explicit surjection
on fundamental groups is derived here. -/
public theorem pathConnected_preimage [PreconnectedSpace X] [PathConnectedSpace A]
    [PathConnectedSpace E] : PathConnectedSpace (p ⁻¹' A) := by
  obtain ⟨m, hm⟩ := hp.surjective a.val
  have : Nonempty (p ⁻¹' A) := ⟨⟨m, by change p m ∈ A; rw [hm]; exact a.property⟩⟩
  refine ⟨this, fun u v ↦ ?_⟩
  let b := proj A p u
  let c := proj A p v
  let u' : p ⁻¹' {b.val} := ⟨u.val, rfl⟩
  let v' : p ⁻¹' {c.val} := ⟨v.val, rfl⟩
  obtain ⟨γ, hγ⟩ := hp.exists_monodromy_eq u' v'
  obtain ⟨β, hβ⟩ := full a hs b c γ
  have he : (hp.restrictPreimage A).monodromy β (mark u') = mark v' := by
    apply Subtype.ext; apply Subtype.ext
    exact (mono hp β u').trans (by rw [hβ]; exact congrArg Subtype.val hγ)
  let w := (hp.restrictPreimage A).liftPathQuotient β (mark u')
  obtain ⟨r, _⟩ := Path.Homotopic.Quotient.mk_surjective w
  exact ⟨r.cast rfl (congrArg Subtype.val he).symm⟩

private lemma subgroup (e : p ⁻¹' {a.val}) :
    (mapOfEq ⟨proj A p, (hp.restrictPreimage A).continuous⟩ (mark e).property).range =
      (mapOfEq ⟨p, hp.continuous⟩ e.property).range.comap (map (inc A) a) := by
  ext γ
  refine ((hp.restrictPreimage A).mem_range_mapOfEq_iff_monodromy_eq (mark e) γ).trans ?_
  refine Iff.trans ?_ (hp.mem_range_mapOfEq_iff_monodromy_eq e (map (inc A) a γ)).symm
  constructor
  · intro h; apply Subtype.ext
    exact (mono hp γ.asHom e).symm.trans (congrArg (fun z ↦ z.val.val) h)
  · intro h; apply Subtype.ext; apply Subtype.ext
    exact (mono hp γ.asHom e).trans (congrArg Subtype.val h)

private abbrev Hom {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {W : Type*}
    (u : Y → W) (v : Z → W) := {h : C(Y, Z) // v ∘ h = u}

private def res (S : Set X) (h : Hom p q) : Hom (proj S p) (proj S q) := by
  let k : C(p ⁻¹' S, F) := h.val.comp (ContinuousMap.subtypeVal (p ⁻¹' S))
  have hk (z : p ⁻¹' S) : k z ∈ q ⁻¹' S := by
    change q (h.val z.val) ∈ S
    rw [show q (h.val z.val) = p z.val from congrFun h.property z.val]; exact z.property
  exact ⟨⟨fun z ↦ ⟨k z, hk z⟩, k.continuous.subtype_mk hk⟩,
    funext fun z ↦ Subtype.ext (congrFun h.property z.val)⟩

private lemma lift_iff [PathConnectedSpace E] [LocallyPathConnectedSpace E] {z : X}
    (e : p ⁻¹' {z}) (f : q ⁻¹' {z}) : (∃ u : Hom p q, u.val e.val = f.val) ↔
    (mapOfEq ⟨p, hp.continuous⟩ e.property).range ≤
      (mapOfEq ⟨q, hq.continuous⟩ f.property).range := by
  obtain ⟨b, rfl⟩ := e
  rw [mapOfEq_rfl, ← hq.exists_lift_iff_range_map_le (f := ⟨p, hp.continuous⟩) (a₀ := b) f.property]
  exact ⟨fun ⟨H, h⟩ ↦ ⟨H.val, h, H.property⟩, fun ⟨K, h, k⟩ ↦ ⟨⟨K, k⟩, h⟩⟩

variable [LocallyPathConnectedSpace X] [PreconnectedSpace X] [PathConnectedSpace A]
  [LocallyPathConnectedSpace A] [PathConnectedSpace E]

include hs hp hq in
private lemma res_bij : Bijective (res (p := p) (q := q) A) := by
  have := pathConnected_preimage a hs hp
  have := hp.locallyPathConnectedSpace
  let rp := hp.restrictPreimage A
  let rq := hq.restrictPreimage A
  have := rp.locallyPathConnectedSpace
  obtain ⟨v, hv⟩ := hp.surjective a.val
  let e : p ⁻¹' {a.val} := ⟨v, hv⟩
  let u := (mark e).val
  constructor
  · intro H K he
    have heq := congrArg (fun t : Hom (proj A p) (proj A q) ↦ (t.val u).val) he
    exact Subtype.ext (DFunLike.coe_injective (hq.eq_of_comp_eq H.val.continuous K.val.continuous
      (H.property.trans K.property.symm) v heq))
  · intro H
    let f : q ⁻¹' {a.val} :=
      ⟨(H.val u).val, (congrArg Subtype.val (congrFun H.property u)).trans hv⟩
    have hre := (lift_iff rp rq (mark e) (mark f)).mp ⟨H, Subtype.ext rfl⟩
    have hsub := (Subgroup.comap_le_comap_of_surjective hs).mp
      ((subgroup a hp e) ▸ (subgroup a hq f) ▸ hre)
    obtain ⟨K, hk⟩ := (lift_iff hp hq e f).mpr hsub
    refine ⟨K, Subtype.ext (DFunLike.coe_injective ?_)⟩
    exact rq.eq_of_comp_eq (res A K).val.continuous H.val.continuous
      ((res A K).property.trans H.property.symm) u (Subtype.ext hk)

/-- **Cover maps are determined on a subspace surjective on the fundamental group.**

Let two coverings lie over a connected, locally path-connected base $X$, with the first total
space path-connected. Suppose $A\subseteq X$ is path-connected, locally path-connected, and
its based fundamental group surjects onto that of $X$. Restriction is a bijection from the
continuous maps over $X$ to the continuous maps of the full restricted covers over $A$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 32(a), printed p. 82, for detecting isomorphisms on a CW one-skeleton. Extension
of arbitrary cover maps under an explicit fundamental-group surjection is derived here. -/
public def mapEquiv : {h : C(E, F) // q ∘ h = p} ≃
    {k : C(p ⁻¹' A, q ⁻¹' A) // A.restrictPreimage q ∘ k = A.restrictPreimage p} :=
  Equiv.ofBijective (res A) (res_bij a hs hp hq)

/-- **Restriction of a map of covers agrees pointwise with that map.**

For coverings over a connected, locally path-connected base, suppose the source is
path-connected and the subspace is path-connected, locally path-connected and surjective on
fundamental groups. On a point lying over the subspace, the restriction bijection simply
applies the original map. In particular its inverse extends the prescribed map on all points.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 32(a), printed p. 82, for detection on the one-skeleton. The pointwise extension
formula for the general criterion is derived here. -/
public theorem mapEquiv_apply (h : {h : C(E, F) // q ∘ h = p}) (z : p ⁻¹' A) :
    ((mapEquiv a hs hp hq h).val z).val = h.val z.val := by exact Eq.refl _

private def restrictDeck (S : Set X) (p : E → X) : deck p →* deck (proj S p) where
  toFun d := ⟨d.val.subtype (p := fun z ↦ z ∈ p ⁻¹' S) (q := fun z ↦ z ∈ p ⁻¹' S)
    (fun z ↦ by change p z ∈ S ↔ p (d • z) ∈ S; rw [deck.proj_smul d z]),
    funext fun z ↦ Subtype.ext (deck.proj_smul d z.val)⟩
  map_one' := Subtype.ext (Homeomorph.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Homeomorph.ext fun _ ↦ rfl)

include hs hp hq in
private lemma based_extension [PathConnectedSpace F] (e : p ⁻¹' {a.val}) (f : q ⁻¹' {a.val})
    (K : (p ⁻¹' A) ≃ₜ (q ⁻¹' A)) (hm : K (mark e).val = (mark f).val)
    (hc : proj A q ∘ K = proj A p) : ∃ H : E ≃ₜ F, H e.val = f.val ∧ q ∘ H = p := by
  have := pathConnected_preimage a hs hp
  have := pathConnected_preimage a hs hq
  have hr := ((hp.restrictPreimage A).exists_based_homeomorph_iff_range_eq (hq.restrictPreimage A)
    (mark e) (mark f)).mp ⟨K, hm, hc⟩
  have hg := Subgroup.comap_injective hs ((subgroup a hp e) ▸ (subgroup a hq f) ▸ hr)
  exact (hp.exists_based_homeomorph_iff_range_eq hq e f).mpr hg

include hs hp in
private lemma deckBij : Bijective (restrictDeck A p) := by
  have := pathConnected_preimage a hs hp
  let rp := hp.restrictPreimage A
  obtain ⟨v, hv⟩ := hp.surjective a.val
  let e : p ⁻¹' {a.val} := ⟨v, hv⟩
  let u := (mark e).val
  refine ⟨fun d d' h ↦ hp.deck_eq_of_smul_eq (e := v)
    (congrArg (fun k : deck (proj A p) ↦ (k • u).val) h), ?_⟩
  intro k
  let f : p ⁻¹' {a.val} := ⟨(k • u).val, (congrArg Subtype.val (deck.proj_smul k u)).trans hv⟩
  obtain ⟨d, hm, hd⟩ := based_extension a hs hp hp e f k.val (Subtype.ext rfl) k.property
  exact ⟨⟨d, hd⟩, rp.deck_eq_of_smul_eq (e := u) (Subtype.ext hm)⟩

/-- **Deck transformations extend uniquely from a subspace carrying all loop classes.**

For a cover with path-connected total space over a connected, locally path-connected space
$X$, let $A\subseteq X$ be path-connected and locally path-connected. If inclusion surjects
on fundamental groups, restriction gives a group isomorphism from the deck group over $X$ to
the deck group of the full preimage over $A$. The original cover need not be regular.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 32(c), printed p. 82, for restriction to the one-skeleton of a connected CW
cover whose open cells project homeomorphically onto base cells. The criterion for the full
preimage of an arbitrary subspace under the stated hypotheses is derived here. -/
public def deckEquiv : deck p ≃* deck (A.restrictPreimage p) :=
  MulEquiv.ofBijective (restrictDeck A p) (deckBij a hs hp)

/-- **A restricted deck transformation acts by its original homeomorphism.**

For a connected, locally path-connected base and a cover with path-connected total space,
restrict to a path-connected, locally path-connected subspace surjective on fundamental groups.
The deck-group isomorphism sends a transformation to its action on each point of the full
preimage, with no change in composition order.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 32(c), printed p. 82, for the restriction map. This representative formula for
the general criterion is derived here. -/
public theorem deckEquiv_apply (d : deck p) (z : p ⁻¹' A) :
    (deckEquiv a hs hp d • z).val = d • z.val := by exact Eq.refl _

include hs hp hq in
/-- **Isomorphism of connected covers is detected by their restrictions.**

Let two coverings with path-connected total spaces lie over a connected, locally
path-connected space $X$. Let $A\subseteq X$ be path-connected and locally path-connected,
with inclusion surjective on the fundamental group. The covers are homeomorphic over $X$ if
and only if their full restrictions to $A$ are homeomorphic over $A$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 32(a), printed p. 82, for the CW one-skeleton. The criterion for arbitrary
subspaces carrying all loop classes is derived here. -/
public theorem exists_homeomorph_iff [PathConnectedSpace F] : (∃ H : E ≃ₜ F, q ∘ H = p) ↔
    ∃ K : (p ⁻¹' A) ≃ₜ (q ⁻¹' A), A.restrictPreimage q ∘ K = A.restrictPreimage p := by
  constructor
  · rintro ⟨H, h⟩
    exact ⟨H.subtype (p := fun z ↦ z ∈ p ⁻¹' A) (q := fun z ↦ z ∈ q ⁻¹' A) (fun z ↦ by
      change p z ∈ A ↔ q (H z) ∈ A
      rw [show q (H z) = p z from congrFun h z]), funext fun z ↦ Subtype.ext (congrFun h z.val)⟩
  · rintro ⟨K, h⟩
    obtain ⟨v, hv⟩ := hp.surjective a.val
    let e : p ⁻¹' {a.val} := ⟨v, hv⟩
    let u := (mark e).val
    let f : q ⁻¹' {a.val} := ⟨(K u).val, (congrArg Subtype.val (congrFun h u)).trans hv⟩
    obtain ⟨H, _, hc⟩ := based_extension a hs hp hq e f K (Subtype.ext rfl) h
    exact ⟨H, hc⟩

include hp hs in
/-- **Regularity of a connected cover is detected on a subspace carrying all loops.**

For a covering with path-connected total space over a connected, locally path-connected base,
let $A$ be a path-connected, locally path-connected subspace whose inclusion surjects on
fundamental groups. The deck group is transitive on each fiber if and only if the deck group of
the restriction is transitive on each restricted fiber.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 32(b), printed p. 82, for the one-skeleton of a connected CW cover whose open
cells project homeomorphically onto base cells. The detection criterion under an explicit
fundamental-group surjectivity assumption is derived here. -/
public theorem regular_iff : (∀ v w : E, p v = p w → ∃ d : deck p, d • v = w) ↔
    ∀ v w : p ⁻¹' A, A.restrictPreimage p v = A.restrictPreimage p w →
      ∃ d : deck (A.restrictPreimage p), d • v = w := by
  let rp := hp.restrictPreimage A
  have := hp.locallyPathConnectedSpace
  have := pathConnected_preimage a hs hp
  have := rp.locallyPathConnectedSpace
  obtain ⟨v, hv⟩ := hp.surjective a.val
  let e : p ⁻¹' {a.val} := ⟨v, hv⟩
  exact (hp.forall_exists_deck_smul_eq_iff_normal e).trans
    ((Subgroup.normal_comap_iff_of_surjective hs).symm.trans (by
      rw [← subgroup a hp e]
      exact (rp.forall_exists_deck_smul_eq_iff_normal (mark e)).symm))

end CoverRestriction
