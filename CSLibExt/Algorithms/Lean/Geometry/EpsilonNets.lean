/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.BoolIndicator
public import Mathlib.Data.Set.Card

/-!
# ε-net and ε-sample of a range space

A range space consists of a ground set and a family of subsets of it. Its traces are obtained
by intersecting the ranges with a set `Y`. Shattering means these traces are the full power set
of `Y`. We use CSLib's binary concept class of the range indicators to express shattering and
use its VC dimension in the bounded case, taking `⊤` when shattered finite sizes are unbounded.

The reference set `x` for a net or sample is finite, nonempty, and contained in the ground set.
Both predicates take `ε ∈ [0, 1]` and require each point of the given multiset to lie in `x`.
A net hits every range whose fraction in `x` is **at least** `ε`. A sample is nonempty and
approximates the fraction of every range to within absolute error `ε`, counting repeated
points with multiplicity. An ordinary subset is represented by its underlying multiset.

## References

* Sariel Har-Peled, *Geometric Approximation Algorithms*, revised online Chapter 7,
  [On Complexity, Sampling, ε-Nets and ε-Samples](https://sarielhp.org/book/chapters/vc_dim.pdf),
  Definitions 7.1.1–7.1.4 (pp. 86–87), 7.3.1 (p. 101) and 7.3.3 (p. 102).
* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  [Lecture 36](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf),
  “Range Spaces”, “Measures, Samples, and Nets” and “VC Dimension” (pp. 212–214).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Set Cslib.MachineLearning.PACLearning

/-- **Range space.** A ground set `X` in an ambient type `α` and a family `R` of subsets of `X`.
Either the ground set or the family may be empty or infinite. See Har-Peled, Definition 7.1.1,
and Mount, Lecture 36, “Range Spaces”. -/
structure RangeSpace (α : Type*) where
  /-- The ground set of points. -/
  ground : Set α
  /-- The family of ranges, regarded as sets in the ambient type. -/
  ranges : Set (Set α)
  /-- Each range is contained in the ground set. -/
  ranges_subset : ranges ⊆ 𝒫 ground

namespace RangeSpace

variable {α : Type*}

/-- **Restriction of a range space.** Intersect each range with `Y` and take `X ∩ Y` as the
new ground set. For `Y ⊆ X` this is the projected space `(Y, R|Y)` of Har-Peled,
Definition 7.1.4, equation (7.1). No finiteness is required. -/
def restrict (S : RangeSpace α) (Y : Set α) : RangeSpace α where
  ground := S.ground ∩ Y
  ranges := (fun r => r ∩ Y) '' S.ranges
  ranges_subset := by
    rintro _ ⟨r, hr, rfl⟩ a ⟨har, haY⟩
    exact ⟨S.ranges_subset hr har, haY⟩

/-- **Ranges unchanged by restriction.** If `Y` contains the ground set, restricting to `Y`
leaves every range unchanged. -/
theorem ranges_restrict_of_subset (S : RangeSpace α) {Y : Set α}
    (hY : S.ground ⊆ Y) : (S.restrict Y).ranges = S.ranges := by
  change (fun r => r ∩ Y) '' S.ranges = S.ranges
  rw [Set.image_congr (g := fun r => r) (fun _ hr =>
    Set.inter_eq_left.mpr ((S.ranges_subset hr).trans hY)), Set.image_id']

/-- **Restriction of a one-range family.** If `r` is the only range, then `r ∩ Y` is the
only range after restricting to `Y`, even if the intersection is empty. -/
theorem ranges_restrict_of_singleton (S : RangeSpace α) (Y : Set α) {r : Set α}
    (hr : S.ranges = {r}) : (S.restrict Y).ranges = {r ∩ Y} := by
  change (fun t => t ∩ Y) '' S.ranges = {r ∩ Y}
  rw [hr, Set.image_singleton]

/-- **Concept class of a range space.** The Boolean classifiers on `α` whose positive sets
are ranges of `S`. They label points outside the ground set `false`. This is the encoding of the
ranges (Har-Peled, Definition 7.1.1) used with CSLib's shattering API. -/
def conceptClass (S : RangeSpace α) : ConceptClass α Bool :=
  {c | c ⁻¹' {true} ∈ S.ranges}

/-- **Membership of a range indicator.** For any set `r` of ambient points, its Boolean
indicator belongs to the concept class of `S` exactly when `r` is a range. -/
theorem boolIndicator_mem_conceptClass_iff (S : RangeSpace α) (r : Set α) :
    r.boolIndicator ∈ S.conceptClass ↔ r ∈ S.ranges := by
  change r.boolIndicator ⁻¹' {true} ∈ S.ranges ↔ r ∈ S.ranges
  rw [r.preimage_boolIndicator_true]

/-- **Shattering by a range space.** The indicator class of `S` shatters `Y` exactly when the
traces on `Y` are its entire power set (Har-Peled, Definition 7.1.4; Mount, Lecture 36,
“VC Dimension”). There is no finiteness assumption, and either condition forces `Y ⊆ S.ground`,
since the trace `Y` itself must be realized. -/
theorem setShatters_conceptClass_iff (S : RangeSpace α) (Y : Set α) :
    SetShatters S.conceptClass Y ↔ (S.restrict Y).ranges = 𝒫 Y := by
  constructor
  · intro h
    apply Subset.antisymm
    · rintro _ ⟨r, _, rfl⟩
      exact inter_subset_right
    · intro t ht
      obtain ⟨c, hc, hct⟩ := h t ht
      exact ⟨c ⁻¹' {true}, hc, hct⟩
  · intro h t ht
    have ht' : t ∈ (S.restrict Y).ranges := h.symm ▸ ht
    obtain ⟨r, hr, hrt⟩ := ht'
    exact ⟨r.boolIndicator, by simpa [conceptClass, r.preimage_boolIndicator_true] using hr,
      by rwa [r.preimage_boolIndicator_true]⟩

/-- **VC dimension of a range space.** The largest size of a finite shattered set, as an extended
natural number. The finite case uses the VC dimension of the indicator class, with value `0`
if there are no shattered sets; the unbounded case is `⊤`. Any shattered set lies in the ground
set, and no finiteness of the ground set or range family is assumed. See Har-Peled,
Definition 7.1.4, and Mount, Lecture 36, “VC Dimension”. -/
noncomputable def vcDim (S : RangeSpace α) : ℕ∞ := by
  classical
  exact if HasFiniteVCDim S.conceptClass then
    (Cslib.MachineLearning.PACLearning.vcDim S.conceptClass : ℕ∞) else ⊤

/-- **VC dimension as an extended supremum.** For any range space, its dimension is the
supremum in `ℕ∞` of the cardinalities of the finite sets shattered by its indicator class. -/
theorem vcDim_eq_iSup_card (S : RangeSpace α) :
    S.vcDim =
      ⨆ s : {s : Finset α // SetShatters S.conceptClass (s : Set α)}, (s.val.card : ℕ∞) := by
  classical
  let size : {s : Finset α // SetShatters S.conceptClass (s : Set α)} → ℕ := fun s => s.val.card
  have hsize : Set.range size = {n : ℕ | ∃ s : Finset α, s.card = n ∧
      SetShatters S.conceptClass (s : Set α)} := by
    ext n
    exact ⟨fun ⟨⟨s, hs⟩, hn⟩ => ⟨s, hn, hs⟩, fun ⟨s, hn, hs⟩ => ⟨⟨s, hs⟩, hn⟩⟩
  change S.vcDim = ⨆ s, (size s : ℕ∞)
  by_cases h : HasFiniteVCDim S.conceptClass
  · have hb : BddAbove (Set.range size) := by rwa [hsize]
    rw [vcDim, ite_eq_left h, ← ENat.natCast_iSup hb]
    change (Cslib.MachineLearning.PACLearning.vcDim S.conceptClass : ℕ∞) =
      ((sSup (Set.range size) : ℕ) : ℕ∞)
    rw [hsize]
    rfl
  · have hb : ¬ BddAbove (Set.range size) := by rwa [hsize]
    rw [vcDim, ite_eq_right h, ENat.iSup_natCast_eq_top.mpr hb]

/-- **Uniform mass of a range.** The real ratio `|r ∩ x| / |x|` for a set `r` and a finite set
`x` of ambient points (Har-Peled, Definition 7.1.2). This ratio is totalized to `0` when `x`
is empty; the net and sample predicates require `x` to be nonempty. -/
noncomputable def rangeMass (x : Finset α) (r : Set α) : ℝ :=
  ((r ∩ (x : Set α)).ncard : ℝ) / x.card

/-- **Uniform mass by filtering.** If membership in `r` is decidable, the mass on a finite
reference set is the number of retained points divided by the total number, as a real ratio.
Both sides are zero if the reference set is empty. -/
theorem rangeMass_eq_card_filter (x : Finset α) (r : Set α) [DecidablePred (· ∈ r)] :
    rangeMass x r = ((x.filter (· ∈ r)).card : ℝ) / x.card := by
  have h : (↑(x.filter (· ∈ r)) : Set α) = r ∩ (x : Set α) := by
    ext a
    simp [and_comm]
  rw [rangeMass, ← h, Set.ncard_coe_finset]

/-- **ε-net of a range space.** For finite nonempty `x ⊆ S.ground` and `0 ≤ ε ≤ 1`, a multiset
`N` supported in `x` is an ε-net if each range of mass at least `ε` contains some point of `N`.
Repetitions do not affect whether a range is hit. `N` may be empty if no range reaches the
threshold. At `ε = 0` even a range of mass zero must be hit. The closed interval `[0, 1]` and
multisets follow the page's conventions: Har-Peled (Definition 7.3.3) states the net definition
for sets. Mount (Lecture 36, “Measures, Samples, and Nets”) uses ordinary subsets
and `ε > 0`. -/
def IsEpsilonNet (S : RangeSpace α) (x : Finset α) (ε : ℝ) (N : Multiset α) : Prop :=
  x.Nonempty ∧ (x : Set α) ⊆ S.ground ∧ ε ∈ Icc (0 : ℝ) 1 ∧
    (∀ a ∈ N, a ∈ x) ∧ ∀ r ∈ S.ranges, ε ≤ rangeMass x r → ∃ a ∈ N, a ∈ r

/-- **ε-sample of a range space.** For finite nonempty `x ⊆ S.ground` and `0 ≤ ε ≤ 1`, a nonempty
multiset `C` supported in `x` is an ε-sample if for every range `r` the absolute difference
between its uniform mass and the real ratio `|C ∩ r| / |C|` is at most `ε`. Both sample counts
include repetitions. Empty multisets are rejected even if there are no ranges. We follow the
page's closed interval `[0, 1]` and multiset conventions, as in Har-Peled (Definitions
7.1.2–7.1.3 and 7.3.1); Mount (Lecture 36, “Measures, Samples, and Nets”) uses ordinary subsets
and `ε > 0`. -/
def IsEpsilonSample (S : RangeSpace α) (x : Finset α) (ε : ℝ) (C : Multiset α) : Prop := by
  classical
  exact x.Nonempty ∧ (x : Set α) ⊆ S.ground ∧ ε ∈ Icc (0 : ℝ) 1 ∧
    C ≠ 0 ∧ (∀ a ∈ C, a ∈ x) ∧
      ∀ r ∈ S.ranges, |rangeMass x r - ((C.filter (· ∈ r)).card : ℝ) / C.card| ≤ ε

/-- **ε-nets via nondisjointness.** The reference set must be nonempty and contained in the
ground set, `ε` must lie in `[0, 1]`, and every member of `N` must lie in `x`. For such inputs
being an ε-net means no range with mass at least `ε` is disjoint from the support of `N`. -/
theorem isEpsilonNet_iff (S : RangeSpace α) (x : Finset α) (ε : ℝ) (N : Multiset α) :
    S.IsEpsilonNet x ε N ↔
      x.Nonempty ∧ (x : Set α) ⊆ S.ground ∧ ε ∈ Icc (0 : ℝ) 1 ∧ (∀ a ∈ N, a ∈ x) ∧
        ∀ r ∈ S.ranges, ε ≤ rangeMass x r → ¬ Disjoint ({a | a ∈ N} : Set α) r := by
  simp only [IsEpsilonNet, Set.not_disjoint_iff, Set.mem_ofPred_eq]

open scoped Classical in
/-- **ε-samples via intervals.** The reference set must be nonempty and contained in the
ground set, `ε` must lie in `[0, 1]`, and `C` must have positive cardinality and be supported
in `x`. The empirical fraction of each range, counting multiplicities, must then belong
to the closed interval from its uniform mass minus `ε` to its uniform mass plus `ε`. -/
theorem isEpsilonSample_iff (S : RangeSpace α) (x : Finset α) (ε : ℝ) (C : Multiset α) :
    S.IsEpsilonSample x ε C ↔
      x.Nonempty ∧ (x : Set α) ⊆ S.ground ∧ ε ∈ Icc (0 : ℝ) 1 ∧ 0 < C.card ∧
        (∀ a ∈ C, a ∈ x) ∧ ∀ r ∈ S.ranges,
          ((C.filter (· ∈ r)).card : ℝ) / C.card ∈ Icc (rangeMass x r - ε) (rangeMass x r + ε) := by
  simp only [IsEpsilonSample, Multiset.card_pos, Set.mem_Icc, abs_sub_le_iff]
  simp_rw [sub_le_comm (a := rangeMass x _), sub_le_iff_le_add']

end RangeSpace

end Cslib.Algorithms.Lean.Geometry
