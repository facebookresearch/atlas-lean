/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import MathlibExt.MeasureTheory.Measure.VitaliNonmeasurable

/-!
# Arbitrary unions of nondegenerate intervals on the line

Group the original intervals by a rational point they contain. Among intervals through one
point, it is enough to reach a countable cofinal and coinitial family of points in the union;
this retains endpoints even when none of the original intervals is open.
-/

public section

open Set MeasureTheory

namespace Real

private lemma countable_cofinal {L : Type*} [LinearOrder L] (ν : ℚ → L)
    (hd : ∀ a b : L, a < b → ∃ r, a < ν r ∧ ν r < b) (S : Set L) :
    ∃ D : Set L, D ⊆ S ∧ D.Countable ∧ ∀ x ∈ S, ∃ y ∈ D, x ≤ y := by
  classical
  let Q := {r : ℚ | ∃ y ∈ S, ν r < y}
  choose y hy hlt using fun r : Q ↦ r.property
  let M := {x | IsGreatest S x}
  have hm : M.Subsingleton := fun _ hx _ hy ↦ hx.unique hy
  refine ⟨range y ∪ M, union_subset (range_subset_iff.mpr hy) (fun _ hx ↦ hx.1),
    (countable_range _).union hm.countable, ?_⟩
  intro x hx
  by_cases h : ∃ z ∈ S, x < z
  · obtain ⟨z, hz, hxz⟩ := h
    obtain ⟨r, hxr, hrz⟩ := hd _ _ hxz
    let i : Q := ⟨r, z, hz, hrz⟩
    exact ⟨_, Or.inl (mem_range_self i), hxr.le.trans (hlt i).le⟩
  · exact ⟨x, Or.inr ⟨hx, fun z hz ↦ le_of_not_gt fun hxz ↦ h ⟨z, hz, hxz⟩⟩, le_rfl⟩

private lemma subfamily_through_point {ι : Type*} (I : ι → Set ℝ) (q : ℝ)
    (hI : ∀ i, (I i).OrdConnected) (hq : ∀ i, q ∈ I i) :
    ∃ J : Set ι, J.Countable ∧ ⋃ i ∈ J, I i = ⋃ i, I i := by
  classical
  let S := ⋃ i, I i
  obtain ⟨B, hB, hcB, hu⟩ := countable_cofinal (fun r ↦ (r : ℝ)) (fun _ _ ↦ exists_rat_btwn) S
  obtain ⟨A, hA, hcA, hl⟩ := countable_cofinal (L := ℝᵒᵈ) (fun r ↦ OrderDual.toDual (r : ℝ))
    (fun a b hab ↦ by
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show (OrderDual.ofDual b : ℝ) < a from hab)
      exact ⟨r, hr', hr⟩) S
  let D : Set ℝ := A ∪ B
  have hs : D ⊆ S := union_subset hA hB
  choose k hk using fun x : D ↦ mem_iUnion.mp (hs x.property)
  let _ : Countable D := (hcA.union hcB).to_subtype
  refine ⟨range k, countable_range _,
    Subset.antisymm (iUnion₂_subset fun i _ ↦ subset_iUnion I i) ?_⟩
  intro x hx
  rcases le_total x q with hxq | hqx
  · obtain ⟨a, ha, hax⟩ := hl x hx
    let t : D := ⟨a, Or.inl ha⟩
    exact mem_iUnion₂.mpr ⟨k t, mem_range_self t, (hI _).out (hk t) (hq _) ⟨hax, hxq⟩⟩
  · obtain ⟨b, hb, hxb⟩ := hu x hx
    let t : D := ⟨b, Or.inr hb⟩
    exact mem_iUnion₂.mpr ⟨k t, mem_range_self t, (hI _).out (hq _) (hk t) ⟨hqx, hxb⟩⟩

/-- **Countable subfamilies suffice for unions of nondegenerate intervals.** Let $I_j$
be real intervals indexed by an arbitrary set, each containing two distinct points. There is
a countable set of indices $C$ with $\bigcup_{j\in C}I_j=\bigcup_j I_j$; boundedness and
any particular endpoint convention are unnecessary.

Source: proved here by selecting a countable subfamily through each rational point.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem exists_countable_subfamily_iUnion_intervals {ι : Type*} (I : ι → Set ℝ)
    (hI : ∀ i, (I i).OrdConnected) (hn : ∀ i, (I i).Nontrivial) :
    ∃ C : Set ι, C.Countable ∧ ⋃ i ∈ C, I i = ⋃ i, I i := by
  classical
  let J (q : ℚ) := {i | (q : ℝ) ∈ I i}
  choose C hc hcover using fun q : ℚ ↦ subfamily_through_point (fun j : J q ↦ I j.1) q
    (fun j ↦ hI j.1) (fun j ↦ j.property)
  refine ⟨⋃ q, Subtype.val '' C q, countable_iUnion (fun q ↦ (hc q).image _),
    Subset.antisymm (iUnion₂_subset fun i _ ↦ subset_iUnion I i) ?_⟩
  rintro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨a, ha, b, hb, hab⟩ := (hn i).exists_lt
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  let j : J q := ⟨i, (hI i).out ha hb ⟨haq.le, hqb.le⟩⟩
  have hx' : x ∈ ⋃ k ∈ C q, I k.val := by rw [hcover]; exact mem_iUnion.mpr ⟨j, hxi⟩
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx'
  exact mem_iUnion₂.mpr ⟨k.1, mem_iUnion.mpr ⟨q, k, hk, rfl⟩, hxk⟩

/-- **Borel measurability for arbitrary unions of nondegenerate intervals.** If every $I_j$
is an interval of the real line containing two distinct points, then $\bigcup_j I_j$ belongs
to the Borel σ-algebra, even when the indexing set is uncountable.

Source: derived here from the countable-subfamily theorem. For a related exercise about the
Lebesgue measurability of a union of unit-radius closed intervals centered on a Lebesgue
measurable set, see Richard F. Bass, *Real Analysis for Graduate Students*, v5.0, §4.6, Exercise
4.18, p. 41.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem measurableSet_iUnion_nontrivial_intervals {ι : Type*} (I : ι → Set ℝ)
    (hI : ∀ i, (I i).OrdConnected) (hn : ∀ i, (I i).Nontrivial) : MeasurableSet (⋃ i, I i) := by
  obtain ⟨C, hc, he⟩ := exists_countable_subfamily_iUnion_intervals I hI hn
  exact he ▸ MeasurableSet.biUnion hc (fun i _ ↦ (hI i).measurableSet)

/-- **A union of degenerate closed intervals need not be Borel.** There exists a subset $S$
of the real line such that $\bigcup_{x\in S}[x,x]$ is not Borel measurable.

Source: derived here by writing a Vitali set as a union of singletons. For the nonmeasurable
set, see Richard F. Bass, *Real Analysis for Graduate Students*, v5.0, §4.4, proof of Theorem
4.16, pp. 35–36.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem exists_not_measurableSet_biUnion_singleton_intervals :
    ∃ S : Set ℝ, ¬MeasurableSet (⋃ x ∈ S, Icc x x) := by
  obtain ⟨S, hs⟩ := vitali_nonmeasurable
  exact ⟨S, fun h ↦ hs (by simpa using h.nullMeasurableSet (μ := volume))⟩

end Real
