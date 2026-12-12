/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.Hausdorff

/-!
# Closed covering projections

A local criterion in terms of intersections of neighborhoods distinguishes closed coverings
from proper coverings. Finite nonempty coverings preserve and reflect compact Hausdorffness.

## References

A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 3, printed p. 79.
-/

public section
open Set Filter Function Topology
namespace CoveringClosure
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

-- No new filter class: keep the indexed condition private, and expose it either
-- explicitly or through the existing cardinal-intersection filter API.
private abbrev Meets (I : Type*) (x : B) := ∀ u : I → Set B,
  (∀ i, u i ∈ 𝓝 x) → (⋂ i, u i) ∈ 𝓝 x

private lemma reindex {I J : Type*} {x : B} (h : Meets I x) {f : I → J}
    (hf : Surjective f) : Meets J x := by
  intro u hu
  rw [← iInter_congr_of_surjective (f := u ∘ f) f hf (fun _ ↦ rfl)]
  exact h (u ∘ f) (fun i ↦ hu (f i))

private lemma meets_open {I : Type*} {U : Set B} (hU : IsOpen U) (x : U) :
    Meets I x.val ↔ Meets I x := by
  have hn := hU.isOpenEmbedding_subtypeVal.map_nhds_eq x
  constructor
  · intro h u hu
    have hu' (i : I) : Subtype.val '' u i ∈ 𝓝 x.val :=
      hU.isOpenMap_subtype_val.image_mem_nhds (hu i)
    have hh := continuous_subtype_val.continuousAt.preimage_mem_nhds (h _ hu')
    exact mem_of_superset hh (fun y hy ↦ mem_iInter.mpr fun i ↦
      (Subtype.val_injective.mem_set_image).mp (mem_iInter.mp hy i))
  · intro h u hu; rw [← hn]; change Subtype.val ⁻¹' (⋂ i, u i) ∈ 𝓝 x
    rw [preimage_iInter]; exact h _ fun i ↦ continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hu i)

private lemma fst_closed {I : Type*} [TopologicalSpace I] [DiscreteTopology I] :
    IsClosedMap (Prod.fst : B × I → B) ↔ ∀ x : B, Meets I x := by
  constructor
  · intro h x u hu
    let O : Set (B × I) := ⋃ i, interior (u i) ×ˢ {i}
    have hO : IsOpen O := isOpen_iUnion fun i ↦ isOpen_interior.prod (isOpen_discrete {i})
    have eq : kernImage Prod.fst O = ⋂ i, interior (u i) := by
      ext b; constructor
      · intro hb; apply mem_iInter.mpr; intro i
        obtain ⟨j, hj, hij⟩ := mem_iUnion.mp (hb (x := (b, i)) rfl)
        have e : i = j := hij; subst j; exact hj
      · intro hb z hz; exact mem_iUnion.mpr ⟨z.2, hz ▸ mem_iInter.mp hb _, rfl⟩
    have hop := isClosedMap_iff_kernImage.mp h hO; rw [eq] at hop
    exact mem_of_superset (hop.mem_nhds (mem_iInter.mpr fun i ↦ mem_interior_iff_mem_nhds.mpr
      (hu i))) (iInter_mono fun _ ↦ interior_subset)
  · intro h; apply isClosedMap_iff_kernImage.mpr; intro O hO
    apply isOpen_iff_mem_nhds.mpr; intro x hx
    let u (i : I) := (fun b : B ↦ (b, i)) ⁻¹' O
    have hu (i : I) : u i ∈ 𝓝 x :=
      (hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hx (x := (x, i)) rfl)
    refine mem_of_superset (h x u hu) ?_
    intro b hb z hz; subst b; exact mem_iInter.mp hb z.2

/-- **When a covering projection is closed.** For a covering map $p:E\to B$ with
possibly empty fibers, the image of every closed set is closed exactly when the following
holds at every $b\in B$: an intersection of neighborhoods of $b$, one for each point
of $p^{-1}(b)$, is still a neighborhood of $b$. No separation axiom is assumed.

Source: This closedness criterion is derived here in connection with the finite-cover
question posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 3, p. 79. -/
theorem closed_iff (hp : IsCoveringMap p) : IsClosedMap p ↔
    ∀ (b : B) (u : (p ⁻¹' {b}) → Set B), (∀ i, u i ∈ 𝓝 b) → (⋂ i, u i) ∈ 𝓝 b := by
  choose hd U hmem ho hpre H coord using hp
  have eq (x : B) : (U x).restrictPreimage p = Prod.fst ∘ H x :=
    funext fun z ↦ Subtype.ext (coord x z).symm
  constructor
  · intro hc x
    have := hd x
    have hloc := hc.restrictPreimage (U x)
    rw [eq] at hloc
    have hfst : IsClosedMap (Prod.fst : U x × (p ⁻¹' {x}) → U x) := by
      simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using
        hloc.comp (H x).symm.isClosedMap
    exact (meets_open (ho x) ⟨x, hmem x⟩).mpr (fst_closed.mp hfst _)
  · intro h
    let V (x : B) : TopologicalSpace.Opens B := ⟨U x, ho x⟩
    have cv : TopologicalSpace.IsOpenCover V := .of_sets ho
      (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hmem x⟩)
    apply cv.isClosedMap_iff_restrictPreimage.mpr; intro x
    change IsClosedMap ((U x).restrictPreimage p); rw [eq]
    apply IsClosedMap.comp _ (H x).isClosedMap
    have := hd x
    apply fst_closed.mpr; intro y
    have ey : IsEvenlyCovered p y.val (p ⁻¹' {x}) := ⟨hd x, U x, y.2, ho x, hpre x, H x, coord x⟩
    exact (meets_open (ho x) y).mp (reindex (h y.val) ey.fiberHomeomorph.symm.surjective)

-- The diagonal downstairs is the image of the diagonal by a proper product map.
private lemma base_t2 [T2Space E] (h : IsProperMap p) (hs : Surjective p) : T2Space B := by
  have eq : Prod.map p p '' diagonal E = diagonal B := by
    apply mapsTo_prodMap_diagonal.image_subset.antisymm
    rintro ⟨b, c⟩ (rfl : b = c); obtain ⟨a, rfl⟩ := hs b; exact ⟨(a, a), rfl, rfl⟩
  exact t2_iff_isClosed_diagonal.mpr (eq ▸ (h.prodMap h).isClosedMap _ isClosed_diagonal)

/-- **Compact Hausdorffness transfers across a finite covering.** Let $p:E\to B$ be
a covering map, surjective and with every fiber finite. Its total space is compact
Hausdorff if and only if the base is compact Hausdorff. The number of sheets need not
be constant across the different components of the base.

Source: Posed as Exercise 3 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, p. 79. -/
theorem compact_hausdorff_iff (hp : IsCoveringMap p) (hs : Surjective p)
    (hf : ∀ x : B, (p ⁻¹' {x}).Finite) :
    CompactSpace E ∧ T2Space E ↔ CompactSpace B ∧ T2Space B := by
  have proper := hp.isProperMap_iff_finite_preimage_singleton.mpr hf
  constructor
  · rintro ⟨hE, hT⟩
    refine ⟨⟨?_⟩, base_t2 proper hs⟩
    rw [← hs.range_eq]; exact isCompact_range hp.continuous
  · rintro ⟨hB, hT⟩
    exact ⟨⟨by simpa only [preimage_univ] using proper.isCompact_preimage isCompact_univ⟩,
      hp.t2Space⟩

omit [TopologicalSpace B] in
/-- **A compact total space bounds all sheet numbers at once.** If a map $p:E\to B$
is injective on a neighborhood of each source point and $E$ is compact, there is one
natural number $N$ such that every fiber injects into an $N$-element set. This applies
to covering maps, without any separation or surjectivity assumption.

Source: This uniform bound is derived here in the setting of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 3, p. 79, which assumes instead that the fibers are finite. -/
theorem uniform_bound (hp : IsLocallyInjective p) [CompactSpace E] :
    ∃ N : ℕ, ∀ b : B, Nonempty ((p ⁻¹' {b}) ↪ Fin N) := by
  classical
  choose U ho hmem hinj using hp
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hmem x⟩)
  have cov (x : E) : ∃ i : T, x ∈ U i.val := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hT (mem_univ x))
    obtain ⟨h, hx⟩ := mem_iUnion.mp hi
    exact ⟨⟨i, h⟩, hx⟩
  choose k hk using cov
  refine ⟨Fintype.card T, fun b ↦ ⟨?_⟩⟩
  let f : (p ⁻¹' {b}) ↪ T := {
    toFun x := k x.val
    inj' := by
      intro x y he; apply Subtype.ext
      change k x.val = k y.val at he
      exact hinj (k x.val).val (hk x.val) (he.symm ▸ hk y.val) (x.property.trans y.property.symm) }
  exact f.trans (Fintype.equivFin T).toEmbedding

/-- **Recognition of coverings with compact Hausdorff total space.** A surjective
covering has compact Hausdorff total space exactly when the base is compact Hausdorff
and all its fibers admit a single finite upper bound on their cardinalities. In this
criterion no finiteness of the fibers is assumed in advance.

Source: The finite-nonempty-fiber case is posed as Exercise 3 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, p. 79. Recognition without prior finiteness and the uniformity are derived here. -/
theorem compact_hausdorff_iff_bounded (hp : IsCoveringMap p) (hs : Surjective p) :
    CompactSpace E ∧ T2Space E ↔ (CompactSpace B ∧ T2Space B) ∧
      ∃ N : ℕ, ∀ b : B, Nonempty ((p ⁻¹' {b}) ↪ Fin N) := by
  have fin {N : ℕ} (f : ∀ b : B, Nonempty ((p ⁻¹' {b}) ↪ Fin N)) (b : B) :
      (p ⁻¹' {b}).Finite := finite_coe_iff.mp (Finite.of_injective _ (f b).some.injective)
  constructor
  · intro h; have := h.1; obtain ⟨N, f⟩ := uniform_bound hp.isLocalHomeomorph.isLocallyInjective
    exact ⟨(compact_hausdorff_iff hp hs (fin f)).mp h, N, f⟩
  · rintro ⟨h, N, f⟩; exact (compact_hausdorff_iff hp hs (fin f)).mpr h

section Cardinal
universe u
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {q : Y → Z}
open Cardinal
private lemma cardinal_form {I : Type u} (b : Z) : Meets I b ↔
    CardinalInterFilter (𝓝 b) (Order.succ (#I)) := by
  classical
  constructor
  · intro h; constructor; intro S hS hmem
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp
    have : Nonempty S := hn.to_subtype
    obtain ⟨e⟩ := (Cardinal.le_def S I).mp (Order.lt_succ_iff.mp hS)
    have r := reindex h (invFun_surjective e.injective) (fun s : S ↦ s.val) (fun s ↦ hmem _ s.2)
    simpa only [sInter_eq_iInter] using r
  · intro h u hu; exact (Filter.cardinal_iInter_mem (Order.lt_succ (#I))).mpr hu

/-- **Cardinality threshold for closed sheets.** A covering is closed exactly when for
each base point the neighborhood filter is closed under intersections of at most as
many sets as there are points of its fiber. Equivalently the filter has the cardinal
intersection property for the successor of that sheet cardinal.

Source: This cardinal formulation is derived here from the covering-space setting
of A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 3, p. 79; the exercise concerns finite fibers. -/
theorem closed_iff_cardinal (hq : IsCoveringMap q) : IsClosedMap q ↔
    ∀ z : Z, CardinalInterFilter (𝓝 z) (Order.succ (#(q ⁻¹' {z}))) :=
  (closed_iff hq).trans (forall_congr' fun z ↦ cardinal_form z)
end Cardinal

private lemma isolated_of_countable {x : B} {I : Type*} [Infinite I] (h : Meets I x)
    (hx : IsGδ ({x} : Set B)) : IsOpen ({x} : Set B) := by
  obtain ⟨u, ho, hu⟩ := hx.eq_iInter_nat
  have hx : x ∈ ⋂ n, u n := hu ▸ mem_singleton x
  have hmem (n : ℕ) : u n ∈ 𝓝 x := (ho n).mem_nhds (mem_iInter.mp hx n)
  have := reindex h (invFun_surjective (Infinite.natEmbedding I).injective) u hmem
  rw [← hu] at this; exact isOpen_iff_mem_nhds.mpr (fun _ e ↦ e ▸ this)

/-- **Closed coverings over bases with countable pseudocharacter.**
Suppose every singleton in the base is a countable intersection of open sets. A
covering map is closed if and only if every nonisolated point has finite fiber. In
particular this applies to first-countable spaces with closed points. Fibers over
isolated points are unrestricted, and empty fibers count as finite.

Source: This distinction between closedness and finiteness is derived here in connection
with the exercise on finite coverings in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 3, p. 79. -/
theorem closed_iff_finite_off_isolated (hp : IsCoveringMap p) (hG : ∀ b : B, IsGδ ({b} : Set B)) :
    IsClosedMap p ↔ ∀ b : B, ¬IsOpen ({b} : Set B) → (p ⁻¹' {b}).Finite := by
  rw [closed_iff hp]; constructor
  · intro h b hb; by_contra hn
    have : Infinite (p ⁻¹' {b}) := Set.infinite_coe_iff.mpr hn
    exact hb (isolated_of_countable (h b) (hG b))
  · intro h b u hu; by_cases hb : IsOpen ({b} : Set B)
    · rw [(isOpen_singleton_iff_nhds_eq_pure b).mp hb]
      exact mem_iInter.mpr fun i ↦ mem_of_mem_nhds (hu i)
    · have : Finite (p ⁻¹' {b}) := h b hb
      exact (Filter.iInter_mem).mpr hu

/-- **Closed and proper coverings coincide without isolated points.** For a covering
of a first-countable space in which points are closed and none is isolated, being a
closed map is equivalent to being proper (continuous, closed and with compact fibers).
No uniform bound on the sheet numbers or connectedness of the base is assumed.

Source: Derived here from the finite-cover setting of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 3, p. 79. -/
theorem closed_iff_proper [FirstCountableTopology B] [T1Space B] (hp : IsCoveringMap p)
    (hn : ∀ b : B, ¬IsOpen ({b} : Set B)) : IsClosedMap p ↔ IsProperMap p := by
  refine ⟨fun h ↦ hp.isProperMap_iff_finite_preimage_singleton.mpr (fun b ↦ ?_),
    IsProperMap.isClosedMap⟩
  exact (closed_iff_finite_off_isolated hp IsGδ.singleton).mp h b (hn b)

section Sharpness
universe u
open Cardinal
variable (S I : Type u) [TopologicalSpace I] [DiscreteTopology I] {κ : Cardinal.{u}}

private lemma product_cover (X D : Type*) [TopologicalSpace X] [TopologicalSpace D]
    [DiscreteTopology D] : IsCoveringMap (Prod.fst : X × D → X) := by
  intro x; apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := D)
  exact ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ,
    (Homeomorph.Set.univ _).trans ((Homeomorph.Set.univ _).symm.prodCongr (Homeomorph.refl D)),
    fun _ ↦ rfl⟩

/-- **Sharp thresholds for a closed product covering.** Let $\kappa$ be an infinite regular
cardinal and let $S$ have at least $\kappa$ elements. Adjoin a point $a$ to $S$: all old
points are isolated, and a set containing $a$ is a neighborhood of $a$ exactly when it
omits fewer than $\kappa$ old points. The resulting space $X$ is Hausdorff and $a$ is not isolated.
For any discrete set $I$, the covering $X\times I\to X$ is a closed map exactly when $|I|<\kappa$.

Source: This sharpness family is derived here for the distinction between closed and
finite-sheeted coverings arising from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 3, p. 79. -/
theorem sharp_threshold (hκ : κ.IsRegular) (hS : κ ≤ #S) :
    letI := nhdsAdjoint (none : Option S) ((cocardinal S hκ).map some)
    T2Space (Option S) ∧ ¬IsOpen ({none} : Set (Option S)) ∧
      IsCoveringMap (Prod.fst : Option S × I → Option S) ∧
      (IsClosedMap (Prod.fst : Option S × I → Option S) ↔ #I < κ) := by
  classical
  let l := (cocardinal S hκ).map some
  let _ := nhdsAdjoint (none : Option S) l
  have hop (s : S) : IsOpen ({some s} : Set (Option S)) := isOpen_singleton_nhdsAdjoint l (by simp)
  have hclosed (s : S) : IsOpen ({some s}ᶜ : Set (Option S)) := by
    intro _; change some ⁻¹' ({some s}ᶜ : Set (Option S)) ∈ cocardinal S hκ
    have eq : some ⁻¹' ({some s} : Set (Option S)) = {s} := by ext; simp
    rw [preimage_compl, eq]; exact (finite_singleton s).compl_mem_cocardinal
  have sep {s : S} {z : Option S} (hz : some s ≠ z) :
      Disjoint (𝓝 (some s)) (𝓝 z) :=
    Filter.disjoint_iff.mpr ⟨_, (hop s).mem_nhds rfl, _, (hclosed s).mem_nhds hz.symm,
      disjoint_compl_right⟩
  have ht : T2Space (Option S) := by
    apply t2Space_iff_disjoint_nhds.mpr; rintro (_ | s) (_ | t) h
    · exact (h rfl).elim
    · exact (sep h.symm).symm
    · exact sep h
    · exact sep h
  refine ⟨ht, ?_, product_cover _ _, ?_⟩
  · intro h; have h' := h (mem_singleton none)
    change some ⁻¹' {none} ∈ cocardinal S hκ at h'
    have eq : some ⁻¹' ({none} : Set (Option S)) = ∅ := by ext; simp
    rw [eq, mem_cocardinal, compl_empty, Cardinal.mk_univ] at h'
    exact (not_lt_of_ge hS) h'
  · rw [fst_closed]; constructor
    · intro h; by_contra! hi
      obtain ⟨T, hT⟩ := le_mk_iff_exists_set.mp hS
      have : Nonempty T := Cardinal.mk_ne_zero_iff.mp (by
        rw [hT]; exact (aleph0_pos.trans_le hκ.aleph0_le).ne')
      obtain ⟨j⟩ := (Cardinal.le_def T I).mp (hT.trans_le hi)
      have hmeet := reindex (h none) (invFun_surjective j.injective)
      have hcut := hmeet (fun t : T ↦ ({some t.val}ᶜ : Set (Option S)))
        (fun t ↦ (hclosed t.val).mem_nhds (by simp))
      rw [nhds_nhdsAdjoint_same] at hcut
      have hsmall := hcut.2
      change some ⁻¹' (⋂ t : T, ({some t.val}ᶜ : Set (Option S))) ∈ cocardinal S hκ at hsmall
      have he : some ⁻¹' (⋂ t : T, ({some t.val}ᶜ : Set (Option S))) = Tᶜ := by
        ext z; simp; grind
      rw [he, mem_cocardinal, compl_compl, hT] at hsmall; exact (lt_irrefl _) hsmall
    · intro hi z u hu; cases z with
      | none =>
        rw [nhds_nhdsAdjoint_same] at hu ⊢
        refine ⟨mem_iInter.mpr (fun i ↦ (hu i).1), ?_⟩
        exact (cardinal_iInter_mem (l := l) hi).mpr fun i ↦ (hu i).2
      | some s =>
        rw [nhds_nhdsAdjoint_of_ne l (by simp : some s ≠ none)] at hu ⊢
        exact mem_iInter.mpr hu
end Sharpness

end CoveringClosure
