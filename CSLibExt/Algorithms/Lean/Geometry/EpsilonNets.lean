/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Basic.Real.Basic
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

/-- **Concept class of a range space.** The Boolean classifiers on `α` whose positive sets
are ranges of `S`. They label points outside the ground set `false`. This is the encoding of the
ranges (Har-Peled, Definition 7.1.1) used with CSLib's shattering API. -/
def conceptClass (S : RangeSpace α) : ConceptClass α Bool :=
  {c | c ⁻¹' {true} ∈ S.ranges}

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

/-- **Uniform mass of a range.** The real ratio `|r ∩ x| / |x|` for a set `r` and a finite set
`x` of ambient points (Har-Peled, Definition 7.1.2). This ratio is totalized to `0` when `x`
is empty; the net and sample predicates require `x` to be nonempty. -/
noncomputable def rangeMass (x : Finset α) (r : Set α) : ℝ :=
  ((r ∩ (x : Set α)).ncard : ℝ) / x.card

/-- **ε-net of a range space.** For finite nonempty `x ⊆ S.ground` and `0 ≤ ε ≤ 1`, a multiset
`N` supported in `x` is an ε-net if each range of mass at least `ε` contains some point of `N`.
Repetitions do not affect whether a range is hit. `N` may be empty if no range reaches the
threshold. At `ε = 0` even a range of mass zero must be hit. See Har-Peled, Definition 7.3.3,
and Mount, Lecture 36, “Measures, Samples, and Nets”. -/
def IsEpsilonNet (S : RangeSpace α) (x : Finset α) (ε : ℝ) (N : Multiset α) : Prop :=
  x.Nonempty ∧ (x : Set α) ⊆ S.ground ∧ ε ∈ Icc (0 : ℝ) 1 ∧
    (∀ a ∈ N, a ∈ x) ∧ ∀ r ∈ S.ranges, ε ≤ rangeMass x r → ∃ a ∈ N, a ∈ r

/-- **ε-sample of a range space.** For finite nonempty `x ⊆ S.ground` and `0 ≤ ε ≤ 1`, a nonempty
multiset `C` supported in `x` is an ε-sample if for every range `r` the absolute difference
between its uniform mass and the real ratio `|C ∩ r| / |C|` is at most `ε`. Both sample counts
include repetitions. Empty multisets are rejected even if there are no ranges. See Har-Peled,
Definitions 7.1.2–7.1.3 and 7.3.1, and Mount, Lecture 36, “Measures, Samples, and Nets”. -/
def IsEpsilonSample (S : RangeSpace α) (x : Finset α) (ε : ℝ) (C : Multiset α) : Prop := by
  classical
  exact x.Nonempty ∧ (x : Set α) ⊆ S.ground ∧ ε ∈ Icc (0 : ℝ) 1 ∧
    C ≠ 0 ∧ (∀ a ∈ C, a ∈ x) ∧
      ∀ r ∈ S.ranges, |rangeMass x r - ((C.filter (· ∈ r)).card : ℝ) / C.card| ≤ ε

end RangeSpace

end Cslib.Algorithms.Lean.Geometry
