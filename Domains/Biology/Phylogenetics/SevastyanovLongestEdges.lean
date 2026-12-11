/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.CharacteristicLength
public import MathlibExt.Probability.BranchingProcess.ReproductionTransform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Branches of a Sevast'yanov tree observed at a fixed time

An individual is a word, stored with its most recent child index first. Reproduction occurs
at death. The root is born at time zero. The closed birth and open death endpoints are
important: at a split the parent already has an interior edge and every newborn has age zero.
-/

@[expose] public section

open AgeDependentBranching MeasureTheory Set

namespace SevastyanovTree

/-- A realization assigns a lifetime–offspring pair to each finite word of natural numbers.
The root is `[]` and `i :: u` denotes child `i` of `u`, numbered starting at zero.
Only words satisfying `occurs` are individuals in the tree.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §2.1. -/
abbrev Marks := List ℕ → LifeMark

/-- Given a probability law `ν` on positive finite lifetimes paired with offspring counts,
the law of the marks is its product over all finite words. Distinct individuals have
independent marks; dependence within each pair is allowed.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §2.1. -/
noncomputable abbrev treeLaw (ν : Measure LifeMark) := Measure.infinitePi (fun _ : List ℕ ↦ ν)

/-- Under the product of copies of the probability law `ν`, the mark of every word `u`
(including words that need not occur) has law `ν`.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §2.1. -/
theorem map_mark (ν : Measure LifeMark) [IsProbabilityMeasure ν] (u : List ℕ) :
    (treeLaw ν).map (fun ω ↦ ω u) = ν := Measure.infinitePi_map_eval _ _

/-- For marks `ω`, the root occurs; a child `i :: u` occurs exactly when its parent `u`
occurs and `i` is strictly less than the parent's offspring count (zero-based indexing).

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §2.1. -/
def occurs (ω : Marks) : List ℕ → Prop
  | [] => True
  | i :: u => occurs ω u ∧ i < (ω u).2

/-- For any assignment of marks, the root is born at zero and the birth time of a child
is the parent's birth time plus its lifetime. This sum along strict ancestors is defined
on all words; it denotes an actual birth only for an occurring word.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §2.1. -/
noncomputable def birth (ω : Marks) : List ℕ → ℝ
  | [] => 0
  | _ :: u => birth ω u + (ω u).1.1

/-- For marks `ω` and word `u`, the death time is birth time plus lifetime. As for birth times,
the time is an individual's death only for an occurring word.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §2.1. -/
noncomputable def death (ω : Marks) (u : List ℕ) : ℝ := birth ω u + (ω u).1.1

/-- A branch is pendant if its individual is alive at observation, and interior if it has
already died, including death exactly at observation.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.2). -/
inductive EdgeKind where
  | pendant
  | interior

/-- For marks `ω` and real observation time `t`, pendant words are the occurring `u` with
`bᵤ ≤ t < dᵤ`, and interior words are the occurring `u` with `dᵤ ≤ t`.
A not-yet-born word contributes to neither class.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.2), §2.1. -/
def edges (ω : Marks) (t : ℝ) : EdgeKind → Set (List ℕ)
  | .pendant => {u | occurs ω u ∧ birth ω u ≤ t ∧ t < death ω u}
  | .interior => {u | occurs ω u ∧ death ω u ≤ t}

/-- The observed length of the edge of `u` is `min(t,dᵤ) − bᵤ`. The expression is total;
it is interpreted as a length only when the word occurs and is born by `t`.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §2.1, final paragraph. -/
noncomputable def edgeLength (ω : Marks) (t : ℝ) (u : List ℕ) : ℝ :=
  min t (death ω u) - birth ω u

/-- If the observation time is strictly before the death time of `u`, the truncated
length is `t − bᵤ`. For an occurring word born by `t`, this is the pendant edge length.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.2) and §2.1. -/
theorem edgeLength_before_death {ω : Marks} {t : ℝ} {u : List ℕ} (ht : t < death ω u) :
    edgeLength ω t u = t - birth ω u := by simp [edgeLength, min_eq_left ht.le]

/-- If `u` dies at or before the observation time, the truncated length is exactly its
lifetime (including at `t = dᵤ`). For an occurring word this is the interior edge length.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.2) and §2.1. -/
theorem edgeLength_of_death_le {ω : Marks} {t : ℝ} {u : List ℕ} (ht : death ω u ≤ t) :
    edgeLength ω t u = (ω u).1.1 := by
  rw [edgeLength, min_eq_right ht, death, add_sub_cancel_left]

/-- With marks `ω`, the union of the pendant and interior classes at any time `t` is exactly
the occurring words born by `t`, and these classes are disjoint.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.2) and §2.1;
partition derived here. -/
theorem edges_partition (ω : Marks) (t : ℝ) :
    edges ω t .pendant ∪ edges ω t .interior = {u | occurs ω u ∧ birth ω u ≤ t} ∧
      Disjoint (edges ω t .pendant) (edges ω t .interior) := by
  constructor
  · ext u
    change (_ ∧ _ ∧ _) ∨ (_ ∧ _) ↔ _ ∧ _
    constructor
    · rintro (⟨hu, hb, _⟩ | ⟨hu, hd⟩)
      · exact ⟨hu, hb⟩
      · exact ⟨hu, (le_add_of_nonneg_right (ω u).1.property.le).trans hd⟩
    · rintro ⟨hu, hb⟩
      rcases lt_or_ge t (death ω u) with h | h
      · exact Or.inl ⟨hu, hb, h⟩
      · exact Or.inr ⟨hu, h⟩
  · exact Set.disjoint_left.mpr fun _ hp hi ↦ hp.2.2.not_ge hi.2

/-- For marks `ω`, time `t`, and class `k`, the longest edge is the extended-real supremum
of the observed lengths of that class. A finite nonempty class gives its maximum; an empty
class gives `−∞`, not zero.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.2) and Theorem 1.2. -/
noncomputable def longest (ω : Marks) (t : ℝ) (k : EdgeKind) : EReal :=
  ⨆ u ∈ edges ω t k, ((edgeLength ω t u : ℝ) : EReal)

/-- If the finite set `s` lists exactly the observed words in class `k` at time `t` for
marks `ω`, the longest edge is the finite supremum of their truncated lengths, with value
`−∞` for the empty list of words.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.2);
finite-set identity derived here. -/
theorem longest_eq_finset_sup {ω : Marks} {t : ℝ} {k : EdgeKind} (s : Finset (List ℕ))
    (hs : (s : Set (List ℕ)) = edges ω t k) :
    longest ω t k = s.sup (fun u ↦ (edgeLength ω t u : EReal)) := by
  unfold longest
  rw [← hs]
  apply le_antisymm
  · exact iSup_le fun u ↦ iSup_le fun hu ↦
      Finset.le_sup (f := fun v ↦ (edgeLength ω t v : EReal)) hu
  · exact Finset.sup_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le hu le_rfl)

/-- For marks `ω`, time `t`, class `k`, and centering length `c`, the extremal point measure
is the sum of unit masses at the observed edge lengths minus `c`, counting multiplicities.
Only words in `edges ω t k` contribute; an empty class gives the zero measure.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.11). -/
noncomputable def centeredCloud (ω : Marks) (t c : ℝ) (k : EdgeKind) : Measure ℝ := by
  classical
  exact Measure.sum fun u : List ℕ ↦
    if u ∈ edges ω t k then Measure.dirac (edgeLength ω t u - c) else 0

/-- Under a lifetime–offspring probability law `ν`, the strict lifetime survival tail at `x`
is the probability of the event `T > x`. In general the definition takes the real measure
of that event, totalized to zero for infinite mass.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.8). -/
noncomputable def lifetimeTail (ν : Measure LifeMark) (x : ℝ) : ℝ := ν.real {p | x < p.1.1}

/-- A joint probability law of strictly positive finite lifetime and offspring has tail one
at zero, and its strict lifetime tail is nonincreasing on the whole real line.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.1), (1.8); derived here. -/
theorem lifetimeTail_properties (ν : Measure LifeMark) [IsProbabilityMeasure ν] :
    lifetimeTail ν 0 = 1 ∧ Antitone (lifetimeTail ν) := by
  constructor
  · simp [lifetimeTail, show {p : LifeMark | 0 < p.1.1} = univ from
      eq_univ_of_forall fun p ↦ p.1.property]
  · exact fun _ _ h ↦ measureReal_mono fun _ hp ↦ lt_of_le_of_lt h hp

/-- For a joint probability law of positive finite lifetime and natural offspring, positive
`α`, and a strict lifetime tail of shift exponent `β ≥ 0` (positive tail and the ratio limit
at every nonnegative shift), the characteristic length divided by time tends to `α/(α+β)`.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, Lemma 2.2. -/
theorem characteristicLength_rate (ν : Measure LifeMark) [IsProbabilityMeasure ν] {α β : ℝ}
    (hα : 0 < α) (hβ : HasShiftExponent (lifetimeTail ν) β) :
    Filter.Tendsto (fun t ↦ characteristicLength (lifetimeTail ν) α t / t) Filter.atTop
      (nhds (α / (α + β))) :=
  tendsto_characteristicLength_div hα (lifetimeTail_properties ν).2 (lifetimeTail_properties ν).1 hβ

/-- For a probability law with mean offspring `m > 1`, exponential lifetime of rate `β > 0`
independent of the offspring count, and time `t > 0`, the value `β(m−1)` solves the
Malthusian equation and gives the exact characteristic length `(1−1/m)t`.
The strict inequality on the totalized real mean rules out a nonintegrable count.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, Remark 2.3;
exact finite-time centering follows from (1.9) for the exponential law. -/
theorem exponential_malthusian_and_length (ν : Measure LifeMark) [IsProbabilityMeasure ν]
    {β m t : ℝ} (hβ : 0 < β) (hm : 1 < m) (ht : 0 < t)
    (hmean : (∫ p : LifeMark, (p.2 : ℝ) ∂ν) = m)
    (hT : ProbabilityTheory.HasLaw (fun p : LifeMark ↦ p.1.1) (ProbabilityTheory.expMeasure β) ν)
    (hind : ProbabilityTheory.IndepFun (fun p : LifeMark ↦ (p.2 : ℝ)) (fun p ↦ p.1.1) ν) :
    reproductionTransform ν (β * (m - 1)) = 1 ∧
    characteristicLength (lifetimeTail ν) (β * (m - 1)) t = (1 - 1 / m) * t := by
  have ha := mul_pos hβ (sub_pos.mpr hm)
  have he (x : ℝ) (hx : 0 < x) : lifetimeTail ν x = Real.exp (-β * x) := by
    have hc := ProbabilityTheory.measureReal_le_of_hasLaw_expMeasure hβ hT hx.le
    have hset : MeasurableSet {p : LifeMark | p.1.1 ≤ x} := by measurability
    have hcompl := probReal_compl_eq_one_sub (μ := ν) hset
    have hsets : {p : LifeMark | p.1.1 ≤ x}ᶜ = {p | x < p.1.1} := by ext; simp
    rw [hsets, hc] at hcompl
    simpa [lifetimeTail, neg_mul] using hcompl
  constructor
  · rw [reproductionTransform_exponential hβ ha.le hT hind, hmean,
      show β + β * (m - 1) = β * m by ring]
    field_simp [hβ.ne', (zero_lt_one.trans hm).ne']
  · rw [characteristicLength_exponential ha hβ.le ht he, show β * (m - 1) + β = β * m by ring]
    field_simp [hβ.ne', (zero_lt_one.trans hm).ne']

/-- The survival event for marks `ω`: at every nonnegative time, at least one word belongs
to the pendant class (has been born and has not yet died).

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §1, Theorem 1.1. -/
def survives (ω : Marks) : Prop := ∀ t : ℝ, 0 ≤ t → (edges ω t .pendant).Nonempty

/-- For marks `ω`, growth parameter `α` and time `t`, sum `Lᵤ exp(-αdᵤ)` over living words.
This is the coming-generation martingale in the branching model when `α` solves (1.3);
the definition alone makes no martingale claim. The real sum is zero if not summable.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.7). -/
noncomputable def martingaleValue (ω : Marks) (α t : ℝ) : ℝ := by
  classical
  exact ∑' u : List ℕ, if u ∈ edges ω t .pendant then
    ((ω u).2 : ℝ) * Real.exp (-α * death ω u) else 0

/-- For a joint law `ν` and `α`, the limiting intensity factor is the reciprocal of
`∫ αT exp(-αT)L`. The real reciprocal and the Bochner integral are totalized to zero
at a zero denominator or a nonintegrable integrand, respectively.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.12). -/
noncomputable def intensityFactor (ν : Measure LifeMark) (α : ℝ) : ℝ :=
  (∫ p, α * p.1.1 * Real.exp (-α * p.1.1) * p.2 ∂ν)⁻¹

end SevastyanovTree
