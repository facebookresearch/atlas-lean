/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Topology.MetricSpace.MagnitudeHomology.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Third magnitude homology of the metric circle

For `r > 0` and every length, the third magnitude homology of `ℝ / (2πr)ℤ` vanishes.

The private tuple calculation is copied from this repository's formalization of K. Gomi's
paper *Smoothness filtration of the magnitude complex*, arXiv:1809.06593v4, Theorem 4.1,
in `FormalizedPapers/Topology/Gomi2019/CircleMagnitudeHomology/Main.lean`.
-/

public section

noncomputable section

open CategoryTheory

namespace Metric

/-- `a < b < c`: `b` lies strictly between `a` and `c`. -/
private abbrev MetricBetween {X : Type*} [MetricSpace X] (a b c : X) : Prop :=
  IsStrictlyBetween a b c

/-- `(a, b, c, d)` is a proper 3-chain of length `ℓ`. -/
private def ProperTripleStep {X : Type*} [MetricSpace X] (ℓ : ℝ) : X × X × X × X → Prop
  | (a, b, c, d) => a ≠ b ∧ b ≠ c ∧ c ≠ d ∧
      dist a b + dist b c + dist c d = ℓ

/-- `(a, b, c, d, e)` is a proper 4-chain of length `ℓ`. -/
private def ProperQuadrupleStep {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    X × X × X × X × X → Prop
  | (a, b, c, d, e) => a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧
      dist a b + dist b c + dist c d + dist d e = ℓ

open scoped Classical in
/-- The magnitude boundary on 3-chains: `-∂₁` if the first interior point is smooth, `+∂₂` if the
second is. -/
private def magnitudeBoundary3 (X : Type*) [MetricSpace X] :
    ((X × X × X × X) →₀ ℤ) →ₗ[ℤ] ((X × X × X) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun (a, b, c, d) =>
    -(if MetricBetween a b c then Finsupp.single (a, c, d) 1 else 0) +
      (if MetricBetween b c d then Finsupp.single (a, b, d) 1 else 0)

open scoped Classical in
/-- The magnitude boundary on 4-chains: `∑ (-1)^i ∂_i` over the smooth interior points. -/
private def magnitudeBoundary4 (X : Type*) [MetricSpace X] :
    ((X × X × X × X × X) →₀ ℤ) →ₗ[ℤ] ((X × X × X × X) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun (a, b, c, d, e) =>
    -(if MetricBetween a b c then Finsupp.single (a, c, d, e) 1 else 0) +
      (if MetricBetween b c d then Finsupp.single (a, b, d, e) 1 else 0) -
      (if MetricBetween c d e then Finsupp.single (a, b, c, e) 1 else 0)

/-- `C_3^ℓ(X)`: chains supported on proper 3-chains of length `ℓ`. -/
private def magnitudeChains3 (X : Type*) [MetricSpace X] (ℓ : ℝ) :
    Submodule ℤ ((X × X × X × X) →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {v | ProperTripleStep ℓ v}

/-- `C_4^ℓ(X)`: chains supported on proper 4-chains of length `ℓ`. -/
private def magnitudeChains4 (X : Type*) [MetricSpace X] (ℓ : ℝ) :
    Submodule ℤ ((X × X × X × X × X) →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {v | ProperQuadrupleStep ℓ v}

/-- The magnitude 3-cycles of length `ℓ`. -/
private def magnitudeCycles3 (X : Type*) [MetricSpace X] (ℓ : ℝ) :
    Submodule ℤ ((X × X × X × X) →₀ ℤ) :=
  magnitudeChains3 X ℓ ⊓ LinearMap.ker (magnitudeBoundary3 X)

/-- The boundaries of magnitude 4-chains of length `ℓ`. -/
private def magnitudeBoundaries3 (X : Type*) [MetricSpace X] (ℓ : ℝ) :
    Submodule ℤ ((X × X × X × X) →₀ ℤ) :=
  (magnitudeChains4 X ℓ).map (magnitudeBoundary4 X)

/-- The third magnitude homology `H_3^ℓ(X)`. -/
private abbrev MagnitudeHomology3 (X : Type*) [MetricSpace X] (ℓ : ℝ) :=
  magnitudeCycles3 X ℓ ⧸
    (magnitudeBoundaries3 X ℓ).comap (magnitudeCycles3 X ℓ).subtype

section TupleProof

private lemma between_ne {X : Type*} [MetricSpace X] {a b c : X} (h : MetricBetween a b c) : a ≠ c := by
  intro hac
  have hab := dist_pos.mpr h.1
  have hbc := dist_nonneg (x := b) (y := c)
  have he := h.2.2
  have hac' : dist a c = 0 := by rw [hac, dist_self]
  rw [hac'] at he
  linarith

private lemma between_reverse {X : Type*} [MetricSpace X] {a b c : X} (h : MetricBetween a b c) :
    MetricBetween c b a := by
  refine ⟨h.2.1.symm, h.1.symm, ?_⟩
  simpa only [dist_comm, add_comm] using h.2.2

private lemma between_trans {X : Type*} [MetricSpace X] {a u b c : X} (hu : MetricBetween a u b)
    (hb : MetricBetween a b c) :
    MetricBetween a u c ∧ MetricBetween u b c := by
  have hac := hb.2.2
  have hab := hu.2.2
  have huc := dist_triangle u b c
  have hauc := dist_triangle a u c
  have hub := dist_pos.mpr hu.2.1
  have hbc := dist_pos.mpr hb.2.1
  have he : dist u b + dist b c = dist u c := by linarith
  have hucne : u ≠ c := by
    intro h
    have he' : dist u c = 0 := by rw [h, dist_self]
    rw [he'] at he
    linarith
  exact ⟨⟨hu.1, hucne, by linarith⟩, ⟨hu.2.1, hb.2.1, he⟩⟩

private lemma between_associative {X : Type*} [MetricSpace X] {a b c d : X} :
    (MetricBetween a b c ∧ MetricBetween a c d) ↔
      (MetricBetween b c d ∧ MetricBetween a b d) := by
  constructor
  · rintro ⟨habc, hacd⟩
    obtain ⟨habd, hbcd⟩ := between_trans habc hacd
    exact ⟨hbcd, habd⟩
  · rintro ⟨hbcd, habd⟩
    obtain ⟨hdca, hcba⟩ := between_trans (between_reverse hbcd) (between_reverse habd)
    exact ⟨between_reverse hcba, between_reverse hdca⟩

private lemma between_small_perturbation {X : Type*} [MetricSpace X] {a u b c : X}
    (hu : MetricBetween a u b)
    (hs : ¬MetricBetween a b c →
      2 * dist a u < dist a b + dist b c - dist a c) :
    MetricBetween u b c ↔ MetricBetween a b c := by
  constructor
  · intro h
    by_contra hn
    have hsmall := hs hn
    have htri := dist_triangle u a c
    rw [dist_comm u a] at htri
    have hu' := hu.2.2
    have h' := h.2.2
    linarith
  · exact fun h => (between_trans hu h).2

private lemma between_defect_pos {X : Type*} [MetricSpace X] {a b c : X} (hab : a ≠ b) (hbc : b ≠ c)
    (h : ¬MetricBetween a b c) :
    0 < dist a b + dist b c - dist a c := by
  have hne : dist a b + dist b c ≠ dist a c := fun he => h ⟨hab, hbc, he⟩
  have := dist_triangle a b c
  exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hne))

private def circleCoord (p : ℝ) [Fact (0 < p)] (x : AddCircle p) : ℝ :=
  (AddCircle.equivIco p (-(p / 2)) x).val

private lemma circleCoord_range (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    -(p / 2) ≤ circleCoord p x ∧ circleCoord p x < p / 2 := by
  have h := (AddCircle.equivIco p (-(p / 2)) x).property
  change -(p / 2) ≤ circleCoord p x ∧ circleCoord p x < -(p / 2) + p at h
  constructor <;> linarith [h.1, h.2]

private lemma circleCoord_coe (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    (circleCoord p x : AddCircle p) = x :=
  AddCircle.coe_equivIco

private lemma circle_norm_coe (p : ℝ) [hp : Fact (0 < p)] {t : ℝ} (ht : |t| ≤ p / 2) :
    ‖(t : AddCircle p)‖ = |t| := by
  apply (AddCircle.norm_coe_eq_abs_iff p hp.out.ne').2
  simpa only [abs_of_pos hp.out] using ht

private lemma circleCoord_abs (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    |circleCoord p x| = ‖x‖ := by
  have h := circleCoord_range p x
  have hn := circle_norm_coe p (abs_le.mpr ⟨h.1, h.2.le⟩)
  rw [circleCoord_coe] at hn
  exact hn.symm

private lemma circleCoord_unique (p : ℝ) [Fact (0 < p)] {t : ℝ} {x : AddCircle p}
    (ht : |t| < p / 2) (hx : (t : AddCircle p) = x) : circleCoord p x = t := by
  have ht' := abs_lt.mp ht
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := -(p / 2)) (AddCircle.equivIco p (-(p / 2)) x).property
    (show t ∈ Set.Ico (-(p / 2)) (-(p / 2) + p) from ⟨ht'.1.le, by linarith [ht'.2]⟩)).mp
  exact (circleCoord_coe p x).trans hx.symm

private lemma circle_dist_bound (p : ℝ) [hp : Fact (0 < p)] (a b : AddCircle p) :
    dist a b ≤ p / 2 := by
  simpa only [dist_eq_norm, abs_of_pos hp.out] using
    (AddCircle.norm_le_half_period p hp.out.ne' (x := a - b))

private lemma circleCoord_dist (p : ℝ) [Fact (0 < p)] (a b : AddCircle p) :
    |circleCoord p (b - a)| = dist a b := by
  rw [circleCoord_abs, ← dist_eq_norm, dist_comm]

private lemma circle_arc_dist (p : ℝ) [Fact (0 < p)] (a : AddCircle p) {s t : ℝ}
    (h : |s - t| ≤ p / 2) :
    dist (a + (s : AddCircle p)) (a + (t : AddCircle p)) = |s - t| := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
  exact circle_norm_coe p h

private def circleStep (p : ℝ) [Fact (0 < p)] (ε : ℝ) (a b : AddCircle p) : AddCircle p :=
  a + ((if 0 < circleCoord p (b - a) then ε else -ε : ℝ) : AddCircle p)

private lemma circleStep_between (p : ℝ) [Fact (0 < p)] {ε : ℝ} (he : 0 < ε)
    (a b : AddCircle p) (hab : ε < dist a b) :
    MetricBetween a (circleStep p ε a b) b ∧ dist a (circleStep p ε a b) = ε := by
  let s := circleCoord p (b - a)
  have hs : |s| = dist a b := circleCoord_dist p a b
  have hsr := circleCoord_range p (b - a)
  have hb : b = a + (s : AddCircle p) := by
    dsimp [s]
    rw [circleCoord_coe, add_sub_cancel]
  have ha : a = a + ((0 : ℝ) : AddCircle p) := by simp
  have hehalf : ε < p / 2 := lt_of_lt_of_le hab (circle_dist_bound p a b)
  by_cases hpos : 0 < s
  · have hes : ε < s := by rw [abs_of_pos hpos] at hs; linarith
    have hu : circleStep p ε a b = a + (ε : AddCircle p) := by simp [circleStep, s, hpos]
    have hdu : dist a (circleStep p ε a b) = ε := by
      rw [hu]
      calc
        dist a (a + (ε : AddCircle p)) = |0 - ε| := by
          conv_lhs => lhs; rw [ha]
          exact circle_arc_dist p a (by simpa [abs_of_pos he] using hehalf.le)
        _ = ε := by simp [abs_of_pos he]
    have hdub : dist (circleStep p ε a b) b = s - ε := by
      rw [hu, hb, circle_arc_dist p a]
      · rw [abs_of_nonpos (by linarith : ε - s ≤ 0)]; ring
      · rw [abs_of_nonpos (by linarith : ε - s ≤ 0)]
        dsimp [s] at hes ⊢
        linarith [hsr.2]
    refine ⟨⟨?_, ?_, ?_⟩, hdu⟩
    · exact dist_pos.mp (by rw [hdu]; exact he)
    · exact dist_pos.mp (by rw [hdub]; linarith)
    · rw [hdu, hdub, ← hs, abs_of_pos hpos]; ring
  · have hsneg : s < 0 := by
      have hsle : s ≤ 0 := le_of_not_gt hpos
      rw [abs_of_nonpos hsle] at hs
      linarith
    have hes : s < -ε := by rw [abs_of_neg hsneg] at hs; linarith
    have hu : circleStep p ε a b = a + ((-ε : ℝ) : AddCircle p) := by
      simp [circleStep, s, hpos]
    have hdu : dist a (circleStep p ε a b) = ε := by
      rw [hu]
      calc
        dist a (a + ((-ε : ℝ) : AddCircle p)) = |0 - -ε| := by
          conv_lhs => lhs; rw [ha]
          exact circle_arc_dist p a (by simpa [abs_of_pos he] using hehalf.le)
        _ = ε := by simp [abs_of_pos he]
    have hdub : dist (circleStep p ε a b) b = -s - ε := by
      rw [hu, hb, circle_arc_dist p a]
      · rw [abs_of_nonneg (by linarith : 0 ≤ -ε - s)]; ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ -ε - s)]
        dsimp [s]
        linarith [hsr.1]
    refine ⟨⟨?_, ?_, ?_⟩, hdu⟩
    · exact dist_pos.mp (by rw [hdu]; exact he)
    · exact dist_pos.mp (by rw [hdub]; linarith)
    · rw [hdu, hdub, ← hs, abs_of_neg hsneg]; ring

private lemma real_direction_sum {s t : ℝ} (hs : s ≠ 0)
    (h : |s + t| = |s| + |t|) : (0 < s + t ↔ 0 < s) := by
  by_cases hsp : 0 < s
  · simp only [hsp, iff_true]
    by_contra hn
    have hn' : s + t ≤ 0 := le_of_not_gt hn
    have ht : t < 0 := by linarith
    rw [abs_of_nonpos hn', abs_of_pos hsp, abs_of_neg ht] at h
    linarith
  · simp only [hsp, iff_false]
    intro hp
    have hsn : s < 0 := lt_of_le_of_ne (le_of_not_gt hsp) hs
    have ht : 0 < t := by linarith
    rw [abs_of_pos hp, abs_of_neg hsn, abs_of_pos ht] at h
    linarith

private lemma circleStep_consistent (p : ℝ) [Fact (0 < p)] (ε : ℝ)
    {a b c : AddCircle p} (h : MetricBetween a b c) (hac : dist a c < p / 2) :
    circleStep p ε a b = circleStep p ε a c := by
  let s := circleCoord p (b - a)
  let t := circleCoord p (c - b)
  have hs : |s| = dist a b := circleCoord_dist p a b
  have ht : |t| = dist b c := circleCoord_dist p b c
  have hst : |s| + |t| = dist a c := by rw [hs, ht]; exact h.2.2
  have hstlt : |s + t| < p / 2 := (abs_add_le s t).trans_lt (hst ▸ hac)
  have hcoe : ((s + t : ℝ) : AddCircle p) = c - a := by
    rw [AddCircle.coe_add]
    dsimp [s, t]
    rw [circleCoord_coe, circleCoord_coe]
    abel
  have hc : circleCoord p (c - a) = s + t := circleCoord_unique p hstlt hcoe
  have heq : |s + t| = |s| + |t| := by
    rw [← hc, circleCoord_dist, hst]
  have hsn : s ≠ 0 := by
    intro hz
    have hab := dist_pos.mpr h.1
    rw [hz, abs_zero] at hs
    linarith
  have hdir := real_direction_sum hsn heq
  simp only [circleStep, hc]
  change a + (↑(if 0 < s then ε else -ε) : AddCircle p) =
    a + (↑(if 0 < s + t then ε else -ε) : AddCircle p)
  simp only [hdir]

private abbrev gen2 {X : Type*} (a b c : X) : (X × X × X) →₀ ℤ :=
  Finsupp.single (a, b, c) 1

private abbrev gen3 {X : Type*} (a b c d : X) : (X × X × X × X) →₀ ℤ :=
  Finsupp.single (a, b, c, d) 1

private abbrev gen4 {X : Type*} (a b c d e : X) : (X × X × X × X × X) →₀ ℤ :=
  Finsupp.single (a, b, c, d, e) 1

open scoped Classical in
private lemma boundary3_gen {X : Type*} [MetricSpace X] (a b c d : X) :
    magnitudeBoundary3 X (gen3 a b c d) =
      -(if MetricBetween a b c then gen2 a c d else 0) +
        (if MetricBetween b c d then gen2 a b d else 0) := by
  simp only [magnitudeBoundary3, gen3, Finsupp.linearCombination_single, one_smul]

open scoped Classical in
private lemma boundary4_gen {X : Type*} [MetricSpace X] (a b c d e : X) :
    magnitudeBoundary4 X (gen4 a b c d e) =
      -(if MetricBetween a b c then gen3 a c d e else 0) +
        (if MetricBetween b c d then gen3 a b d e else 0) -
        (if MetricBetween c d e then gen3 a b c e else 0) := by
  simp only [magnitudeBoundary4, gen4, Finsupp.linearCombination_single, one_smul]

private lemma boundary4_mem {X : Type*} [MetricSpace X] {ℓ : ℝ} {a b c d e : X}
    (h : ProperQuadrupleStep ℓ (a, b, c, d, e)) :
    magnitudeBoundary4 X (gen4 a b c d e) ∈ magnitudeBoundaries3 X ℓ := by
  exact ⟨gen4 a b c d e, Finsupp.single_mem_supported ℤ 1 h, rfl⟩

private def insert3 (p : ℝ) [Fact (0 < p)] (ε : ℝ) :
    (((AddCircle p) × (AddCircle p) × (AddCircle p)) →₀ ℤ) →ₗ[ℤ]
      (((AddCircle p) × (AddCircle p) × (AddCircle p) × (AddCircle p)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun (a, b, c) => gen3 a (circleStep p ε a b) b c

private lemma insert3_gen (p : ℝ) [Fact (0 < p)] (ε : ℝ) (a b c : AddCircle p) :
    insert3 p ε (gen2 a b c) = gen3 a (circleStep p ε a b) b c := by
  simp only [insert3, gen2, Finsupp.linearCombination_single, one_smul]

open scoped Classical in
private lemma insertion_identity (p : ℝ) [Fact (0 < p)] (ε : ℝ)
    (a b c d : AddCircle p)
    (hu : MetricBetween a (circleStep p ε a b) b)
    (hp : MetricBetween (circleStep p ε a b) b c ↔ MetricBetween a b c) :
    gen3 a b c d + insert3 p ε (magnitudeBoundary3 (AddCircle p) (gen3 a b c d)) =
      -magnitudeBoundary4 (AddCircle p) (gen4 a (circleStep p ε a b) b c d) +
        if MetricBetween a b c then
          gen3 a (circleStep p ε a b) c d - gen3 a (circleStep p ε a c) c d
        else 0 := by
  rw [boundary3_gen, boundary4_gen]
  by_cases h1 : MetricBetween a b c <;>
    by_cases h2 : MetricBetween b c d <;>
      simp only [hu, hp, h1, h2, ite_true, ite_false, map_add, map_neg, map_zero,
        insert3_gen] <;> abel

private lemma antipodal_difference_boundary (p : ℝ) [Fact (0 < p)] {ℓ ε : ℝ}
    {a u v c d : AddCircle p} (hu : MetricBetween a u c) (hv : MetricBetween a v c)
    (huε : dist a u = ε) (hvε : dist a v = ε)
    (hac : dist a c = p / 2) (hε : 2 * ε < dist c d)
    (hcd : c ≠ d) (hℓ : dist a c + dist c d = ℓ) :
    gen3 a u c d - gen3 a v c d ∈ magnitudeBoundaries3 (AddCircle p) ℓ := by
  have hcdpos := dist_pos.mpr hcd
  let y := circleStep p (dist c d / 2) c d
  obtain ⟨hy, hdy⟩ := circleStep_between p (by linarith : 0 < dist c d / 2) c d
    (by linarith : dist c d / 2 < dist c d)
  change MetricBetween c y d at hy
  change dist c y = dist c d / 2 at hdy
  have hsing : ∀ w : AddCircle p, MetricBetween a w c → dist a w = ε →
      ¬MetricBetween w c y := by
    intro w hw hwε hs
    have hbound := circle_dist_bound p w y
    have hw' := hw.2.2
    have hs' := hs.2.2
    rw [hwε, hac] at hw'
    linarith
  have hpw : ∀ w : AddCircle p, MetricBetween a w c →
      ProperQuadrupleStep ℓ (a, w, c, y, d) := by
    intro w hw
    refine ⟨hw.1, hw.2.1, hy.1, hy.2.1, ?_⟩
    have hw' := hw.2.2
    have hy' := hy.2.2
    linarith
  have hbu := boundary4_mem (hpw u hu)
  have hbv := boundary4_mem (hpw v hv)
  have hdiff := (magnitudeBoundaries3 (AddCircle p) ℓ).sub_mem hbv hbu
  rw [boundary4_gen, boundary4_gen] at hdiff
  simpa only [hu, hv, hy, hsing u hu huε, hsing v hv hvε,
    ite_true, ite_false, add_zero, neg_sub_neg, sub_sub_sub_cancel_left] using hdiff

open scoped Classical in
private def insertionBound (p : ℝ) :
    AddCircle p × AddCircle p × AddCircle p × AddCircle p → ℝ
  | (a, b, c, d) => min (dist a b) (min (dist c d / 2)
      (if MetricBetween a b c then 1 else (dist a b + dist b c - dist a c) / 2))

open scoped Classical in
private lemma insertionBound_pos (p : ℝ) {ℓ : ℝ} {a b c d : AddCircle p}
    (h : ProperTripleStep ℓ (a, b, c, d)) : 0 < insertionBound p (a, b, c, d) := by
  rcases h with ⟨hab, hbc, hcd, _⟩
  apply lt_min (dist_pos.mpr hab)
  apply lt_min (half_pos (dist_pos.mpr hcd))
  by_cases h : MetricBetween a b c
  · simp [h]
  · simpa only [h, ite_false] using half_pos (between_defect_pos hab hbc h)

open scoped Classical in
private lemma insertion_boundary (p : ℝ) [Fact (0 < p)] {ℓ ε : ℝ}
    (he : 0 < ε) {a b c d : AddCircle p}
    (h : ProperTripleStep ℓ (a, b, c, d))
    (hb : ε < insertionBound p (a, b, c, d)) :
    gen3 a b c d + insert3 p ε (magnitudeBoundary3 (AddCircle p) (gen3 a b c d)) ∈
      magnitudeBoundaries3 (AddCircle p) ℓ := by
  have hεab : ε < dist a b := lt_of_lt_of_le hb (min_le_left _ _)
  have hεcd : 2 * ε < dist c d := by
    have hh : ε < dist c d / 2 :=
      lt_of_lt_of_le hb ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hεsing : ¬MetricBetween a b c → 2 * ε < dist a b + dist b c - dist a c := by
    intro hn
    have hh : ε < (if MetricBetween a b c then 1
        else (dist a b + dist b c - dist a c) / 2) :=
      lt_of_lt_of_le hb ((min_le_right _ _).trans (min_le_right _ _))
    rw [ite_eq_right hn] at hh
    linarith
  obtain ⟨hu, hdu⟩ := circleStep_between p he a b hεab
  have hp : MetricBetween (circleStep p ε a b) b c ↔ MetricBetween a b c :=
    between_small_perturbation hu (by simpa only [hdu] using hεsing)
  rw [insertion_identity p ε a b c d hu hp]
  apply (magnitudeBoundaries3 (AddCircle p) ℓ).add_mem
  · apply (magnitudeBoundaries3 (AddCircle p) ℓ).neg_mem
    apply boundary4_mem
    refine ⟨hu.1, hu.2.1, h.2.1, h.2.2.1, ?_⟩
    have hlen := h.2.2.2
    have hbetween := hu.2.2
    linarith
  · by_cases habc : MetricBetween a b c
    · rw [ite_eq_left habc]
      rcases (circle_dist_bound p a c).lt_or_eq with hac | hac
      · rw [circleStep_consistent p ε habc hac, sub_self]
        exact (magnitudeBoundaries3 (AddCircle p) ℓ).zero_mem
      · have hεac : ε < dist a c := by
          have hbc := dist_nonneg (x := b) (y := c)
          have heq := habc.2.2
          linarith
        obtain ⟨hv, hdv⟩ := circleStep_between p he a c hεac
        apply antipodal_difference_boundary p (between_trans hu habc).1 hv hdu hdv
          hac hεcd h.2.2.1
        have hlen := h.2.2.2
        have heq := habc.2.2
        linarith
    · rw [ite_eq_right habc]
      exact (magnitudeBoundaries3 (AddCircle p) ℓ).zero_mem

private lemma finite_positive_lower_bound {A : Type*} (s : Finset A) (f : A → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε < f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨ε, he, hε⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine ⟨min ε (f a / 2), lt_min he (half_pos hfa), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (hε b hb)

private lemma map_sum_generators {A M : Type*} [AddCommGroup M] [Module ℤ M]
    (L : (A →₀ ℤ) →ₗ[ℤ] M) (c : A →₀ ℤ) :
    L c = c.sum (fun a n => n • L (Finsupp.single a 1)) := by
  have hrep : c.sum (fun a n => n • Finsupp.single a (1 : ℤ)) = c := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using Finsupp.sum_single c
  calc
    L c = L (c.sum (fun a n => n • Finsupp.single a 1)) := congrArg L hrep.symm
    _ = c.sum (fun a n => n • L (Finsupp.single a 1)) := by
      simp only [Finsupp.sum, map_sum, map_zsmul]

open scoped Classical in
private lemma conditional_add {M : Type*} [AddZeroClass M] (P : Prop) (x y : M) :
    (if P then x + y else 0) = (if P then x else 0) + (if P then y else 0) := by
  by_cases h : P <;> simp [h]

open scoped Classical in
private lemma conditional_neg {M : Type*} [AddGroup M] (P : Prop) (x : M) :
    (if P then -x else 0) = -(if P then x else 0) := by
  by_cases h : P <;> simp [h]

open scoped Classical in
private lemma conditional_map {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (L : M →ₗ[ℤ] N) (P : Prop) (x : M) :
    L (if P then x else 0) = if P then L x else 0 := by
  by_cases h : P <;> simp [h]

open scoped Classical in
private lemma boundary_squared_gen {X : Type*} [MetricSpace X] (a b c d e : X) :
    magnitudeBoundary3 X (magnitudeBoundary4 X (gen4 a b c d e)) = 0 := by
  simp only [boundary4_gen, map_sub, map_add, map_neg, conditional_map,
    boundary3_gen, conditional_add, conditional_neg, ← ite_and]
  simp only [between_associative (a := a) (b := b) (c := c) (d := d),
    between_associative (a := b) (b := c) (c := d) (d := e),
    and_comm (a := MetricBetween c d e) (b := MetricBetween a b c)]
  abel

private lemma boundary_squared {X : Type*} [MetricSpace X] (w : (X × X × X × X × X) →₀ ℤ) :
    magnitudeBoundary3 X (magnitudeBoundary4 X w) = 0 := by
  change ((magnitudeBoundary3 X).comp (magnitudeBoundary4 X)) w = 0
  rw [map_sum_generators]
  apply Finset.sum_eq_zero
  rintro ⟨a, b, c, d, e⟩ _
  simp only [LinearMap.comp_apply, boundary_squared_gen, smul_zero]

open scoped Classical in
private lemma boundary4_preserves_length {X : Type*} [MetricSpace X] {ℓ : ℝ} {a b c d e : X}
    (h : ProperQuadrupleStep ℓ (a, b, c, d, e)) :
    magnitudeBoundary4 X (gen4 a b c d e) ∈ magnitudeChains3 X ℓ := by
  rcases h with ⟨hab, hbc, hcd, hde, hlen⟩
  rw [boundary4_gen]
  apply Submodule.sub_mem
  · apply Submodule.add_mem
    · apply Submodule.neg_mem
      split_ifs with h
      · apply Finsupp.single_mem_supported ℤ 1
        refine ⟨between_ne h, hcd, hde, ?_⟩
        have heq := h.2.2
        linarith
      · exact Submodule.zero_mem _
    · split_ifs with h
      · apply Finsupp.single_mem_supported ℤ 1
        refine ⟨hab, between_ne h, hde, ?_⟩
        have heq := h.2.2
        linarith
      · exact Submodule.zero_mem _
  · split_ifs with h
    · apply Finsupp.single_mem_supported ℤ 1
      refine ⟨hab, hbc, between_ne h, ?_⟩
      have heq := h.2.2
      linarith
    · exact Submodule.zero_mem _

private lemma boundaries_are_cycles {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    magnitudeBoundaries3 X ℓ ≤ magnitudeCycles3 X ℓ := by
  rintro z ⟨w, hw, rfl⟩
  constructor
  · rw [map_sum_generators]
    apply Submodule.sum_mem
    rintro ⟨a, b, c, d, e⟩ hv
    apply Submodule.smul_mem
    exact boundary4_preserves_length (hw hv)
  · exact boundary_squared w

open scoped Classical in
private lemma boundary3_preserves_length {X : Type*} [MetricSpace X] {ℓ : ℝ} {a b c d : X}
    (h : ProperTripleStep ℓ (a, b, c, d)) :
    magnitudeBoundary3 X (gen3 a b c d) ∈
      Finsupp.supported ℤ ℤ {v : X × X × X |
        v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ dist v.1 v.2.1 + dist v.2.1 v.2.2 = ℓ} := by
  rcases h with ⟨hab, hbc, hcd, hlen⟩
  rw [boundary3_gen]
  apply Submodule.add_mem
  · apply Submodule.neg_mem
    split_ifs with h
    · apply Finsupp.single_mem_supported ℤ 1
      refine ⟨between_ne h, hcd, ?_⟩
      have heq := h.2.2
      linarith
    · exact Submodule.zero_mem _
  · split_ifs with h
    · apply Finsupp.single_mem_supported ℤ 1
      refine ⟨hab, between_ne h, ?_⟩
      have heq := h.2.2
      linarith
    · exact Submodule.zero_mem _

private lemma boundary3_chains {X : Type*} [MetricSpace X] {ℓ : ℝ} (z : (X × X × X × X) →₀ ℤ)
    (hz : z ∈ magnitudeChains3 X ℓ) :
    magnitudeBoundary3 X z ∈
      Finsupp.supported ℤ ℤ {v : X × X × X |
        v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ dist v.1 v.2.1 + dist v.2.1 v.2.2 = ℓ} := by
  rw [map_sum_generators]
  apply Submodule.sum_mem
  rintro ⟨a, b, c, d⟩ hv
  apply Submodule.smul_mem
  exact boundary3_preserves_length (hz hv)

private lemma homology3_subsingleton_iff {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    Subsingleton (MagnitudeHomology3 X ℓ) ↔
      magnitudeBoundaries3 X ℓ = magnitudeCycles3 X ℓ := by
  unfold MagnitudeHomology3
  constructor
  · intro h
    apply le_antisymm (boundaries_are_cycles ℓ)
    intro z hz
    have he : (Submodule.Quotient.mk (⟨z, hz⟩ : magnitudeCycles3 X ℓ) :
        magnitudeCycles3 X ℓ ⧸
          (magnitudeBoundaries3 X ℓ).comap (magnitudeCycles3 X ℓ).subtype) = 0 := h.elim _ _
    exact (Submodule.Quotient.mk_eq_zero
      ((magnitudeBoundaries3 X ℓ).comap (magnitudeCycles3 X ℓ).subtype)).mp he
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    refine Submodule.Quotient.induction_on _ x (fun z => ?_)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change z.val ∈ magnitudeBoundaries3 X ℓ
    rw [h]
    exact z.property

private lemma circle_cycle_is_boundary (p : ℝ) [Fact (0 < p)] (ℓ : ℝ)
    (z : ((AddCircle p) × (AddCircle p) × (AddCircle p) × (AddCircle p)) →₀ ℤ)
    (hz : z ∈ magnitudeCycles3 (AddCircle p) ℓ) :
    z ∈ magnitudeBoundaries3 (AddCircle p) ℓ := by
  have hproper : ∀ v ∈ z.support, ProperTripleStep ℓ v := hz.1
  obtain ⟨ε, hε, hεbound⟩ := finite_positive_lower_bound z.support (insertionBound p)
    (fun ⟨a, b, c, d⟩ hv => insertionBound_pos p (hproper (a, b, c, d) hv))
  let L := (LinearMap.id : (_ →₀ ℤ) →ₗ[ℤ] (_ →₀ ℤ)) +
    (insert3 p ε).comp (magnitudeBoundary3 (AddCircle p))
  have hL : L z ∈ magnitudeBoundaries3 (AddCircle p) ℓ := by
    rw [map_sum_generators L z]
    apply Submodule.sum_mem
    intro v hv
    apply Submodule.smul_mem
    rcases v with ⟨a, b, c, d⟩
    exact insertion_boundary p hε (hproper (a, b, c, d) hv) (hεbound (a, b, c, d) hv)
  have hzero : magnitudeBoundary3 (AddCircle p) z = 0 := hz.2
  simpa only [L, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    hzero, map_zero, add_zero] using hL

end TupleProof

private theorem circleTuple_vanishes (r : ℝ) (hr : 0 < r) (ℓ : ℝ) :
    Subsingleton (MagnitudeHomology3 (AddCircle (2 * Real.pi * r)) ℓ) := by
  let : Fact (0 < 2 * Real.pi * r) := ⟨mul_pos (mul_pos zero_lt_two Real.pi_pos) hr⟩
  apply (homology3_subsingleton_iff ℓ).mpr
  apply le_antisymm (boundaries_are_cycles ℓ)
  exact fun z hz => circle_cycle_is_boundary (2 * Real.pi * r) ℓ z hz

section TupleAgreement

open scoped BigOperators

private def ProperPairStep {X : Type*} [MetricSpace X] (ℓ : ℝ) : X × X × X → Prop
  | (a, b, c) => a ≠ b ∧ b ≠ c ∧ dist a b + dist b c = ℓ

private abbrev tupleChains2 (X : Type*) [MetricSpace X] (ℓ : ℝ) :
    Submodule ℤ ((X × X × X) →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {v | ProperPairStep ℓ v}

private def tupleEquiv2 {X : Type*} : (Fin 3 → X) ≃ X × X × X :=
  (Fin.consEquiv _).symm.trans (Equiv.prodCongr (Equiv.refl X) (finTwoArrowEquiv X))

private def tupleEquiv3 {X : Type*} : (Fin 4 → X) ≃ X × X × X × X :=
  (Fin.consEquiv _).symm.trans (Equiv.prodCongr (Equiv.refl X) tupleEquiv2)

private def tupleEquiv4 {X : Type*} : (Fin 5 → X) ≃ X × X × X × X × X :=
  (Fin.consEquiv _).symm.trans (Equiv.prodCongr (Equiv.refl X) tupleEquiv3)

private def toTuple {X : Type*} [MetricSpace X] {T : Type*} {n : ℕ} {ℓ : ℝ} (e : (Fin (n + 1) → X) ≃ T)
    (p : T → Prop)
    (h : ∀ x, ((∀ i : Fin n, x i.castSucc ≠ x i.succ) ∧ chainLength x = ℓ) ↔ p (e x)) :
    (ProperChain X n ℓ →₀ ℤ) ≃ₗ[ℤ] Finsupp.supported ℤ ℤ {v | p v} :=
  (Finsupp.lcongr (e.subtypeEquiv h) (LinearEquiv.refl ℤ ℤ)).trans
    (Finsupp.supportedEquivFinsupp {v | p v}).symm

private theorem toTuple_single {X : Type*} [MetricSpace X] {T : Type*} {n : ℕ} {ℓ : ℝ}
    (e : (Fin (n + 1) → X) ≃ T) (p : T → Prop)
    (h : ∀ x, ((∀ i : Fin n, x i.castSucc ≠ x i.succ) ∧ chainLength x = ℓ) ↔ p (e x))
    (x : ProperChain X n ℓ) :
    (toTuple e p h (Finsupp.single x 1)).val = Finsupp.single (e x.val) 1 := by
  simp only [toTuple, LinearEquiv.trans_apply, Finsupp.lcongr_single, LinearEquiv.refl_apply]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

private def toTuple2 {X : Type*} [MetricSpace X] (ℓ : ℝ) : (ProperChain X 2 ℓ →₀ ℤ) ≃ₗ[ℤ] tupleChains2 X ℓ :=
  toTuple tupleEquiv2 (ProperPairStep ℓ) (by
    intro x
    simp only [chainLength, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      IsEmpty.forall_iff, and_true, add_zero]
    change (_ ∧ _) ∧ _ ↔ _ ∧ _ ∧ _
    rw [and_assoc]
    rfl)

private def toTuple3 {X : Type*} [MetricSpace X]
    (ℓ : ℝ) : (ProperChain X 3 ℓ →₀ ℤ) ≃ₗ[ℤ] magnitudeChains3 X ℓ :=
  toTuple tupleEquiv3 (ProperTripleStep ℓ) (by
    intro x
    simp only [chainLength, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      IsEmpty.forall_iff, and_true, add_zero]
    change (_ ∧ _ ∧ _) ∧ (_ + (_ + _) : ℝ) = ℓ ↔ _ ∧ _ ∧ _ ∧ (_ + _ + _ : ℝ) = ℓ
    rw [and_assoc, and_assoc, add_assoc]
    rfl)

private def toTuple4 {X : Type*} [MetricSpace X]
    (ℓ : ℝ) : (ProperChain X 4 ℓ →₀ ℤ) ≃ₗ[ℤ] magnitudeChains4 X ℓ :=
  toTuple tupleEquiv4 (ProperQuadrupleStep ℓ) (by
    intro x
    simp only [chainLength, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      IsEmpty.forall_iff, and_true, add_zero]
    change (_ ∧ _ ∧ _ ∧ _) ∧ (_ + (_ + (_ + _)) : ℝ) = ℓ ↔
      _ ∧ _ ∧ _ ∧ _ ∧ (_ + _ + _ + _ : ℝ) = ℓ
    simp only [and_assoc, add_assoc]
    rfl)

private def tupleShortComplex (X : Type*) [MetricSpace X] (ℓ : ℝ) :
    ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk
    (ModuleCat.ofHom (((magnitudeBoundary4 X).comp (magnitudeChains4 X ℓ).subtype).codRestrict
      (magnitudeChains3 X ℓ) (fun w => (boundaries_are_cycles ℓ ⟨w.val, w.property, rfl⟩).1)))
    (ModuleCat.ofHom (((magnitudeBoundary3 X).comp (magnitudeChains3 X ℓ).subtype).codRestrict
      (tupleChains2 X ℓ) (fun z => boundary3_chains z.val z.property)))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact Subtype.ext (boundary_squared w.val))

private def tupleCyclesEquiv {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    magnitudeCycles3 X ℓ ≃ₗ[ℤ] LinearMap.ker (tupleShortComplex X ℓ).g.hom where
  toFun z := ⟨⟨z.val, z.property.1⟩, Subtype.ext z.property.2⟩
  invFun z := ⟨z.val.val, ⟨z.val.property, congrArg Subtype.val z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tupleQuotientEquiv {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    MagnitudeHomology3 X ℓ ≃ₗ[ℤ] (tupleShortComplex X ℓ).moduleCatLeftHomologyData.H :=
  Submodule.Quotient.equiv _ _ (tupleCyclesEquiv ℓ) (by
    ext z
    change (∃ a : magnitudeCycles3 X ℓ, a.val ∈ magnitudeBoundaries3 X ℓ ∧
        tupleCyclesEquiv ℓ a = z) ↔
      z ∈ LinearMap.range (tupleShortComplex X ℓ).moduleCatToCycles
    constructor
    · rintro ⟨a, ⟨w, hw, he⟩, rfl⟩
      exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext he)⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(tupleCyclesEquiv ℓ).symm _, ⟨w.val, w.property, rfl⟩,
        (tupleCyclesEquiv ℓ).apply_symm_apply _⟩)

private theorem toTuple2_single {X : Type*} [MetricSpace X] {ℓ : ℝ} (x : ProperChain X 2 ℓ) :
    (toTuple2 ℓ (Finsupp.single x 1)).val = gen2 (x.val 0) (x.val 1) (x.val 2) :=
  toTuple_single tupleEquiv2 (ProperPairStep ℓ) _ x

private theorem toTuple3_single {X : Type*} [MetricSpace X] {ℓ : ℝ} (x : ProperChain X 3 ℓ) :
    (toTuple3 ℓ (Finsupp.single x 1)).val = gen3 (x.val 0) (x.val 1) (x.val 2) (x.val 3) :=
  toTuple_single tupleEquiv3 (ProperTripleStep ℓ) _ x

private theorem toTuple4_single {X : Type*} [MetricSpace X] {ℓ : ℝ} (x : ProperChain X 4 ℓ) :
    (toTuple4 ℓ (Finsupp.single x 1)).val =
      gen4 (x.val 0) (x.val 1) (x.val 2) (x.val 3) (x.val 4) :=
  toTuple_single tupleEquiv4 (ProperQuadrupleStep ℓ) _ x

open scoped Classical in
private theorem tuple_boundary3 {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    (magnitudeBoundary3 X).comp ((magnitudeChains3 X ℓ).subtype.comp (toTuple3 ℓ).toLinearMap) =
      ((tupleChains2 X ℓ).subtype.comp (toTuple2 ℓ).toLinearMap).comp
        ((magnitudeComplex X ℓ).d 3 2).hom := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  change magnitudeBoundary3 X ((toTuple3 ℓ) (Finsupp.single x 1)).val =
    ((tupleChains2 X ℓ).subtype.comp (toTuple2 ℓ).toLinearMap)
      ((magnitudeComplex X ℓ).d (2 + 1) 2 (Finsupp.single x 1))
  rw [toTuple3_single, boundary3_gen, magnitudeComplex_d_single, Fin.sum_univ_two]
  simp only [map_add, map_smul, apply_dite, map_zero, LinearMap.comp_apply,
    LinearEquiv.coe_coe, Submodule.subtype_apply, toTuple2_single]
  by_cases h₁ : MetricBetween (x.val 0) (x.val 1) (x.val 2) <;>
    by_cases h₂ : MetricBetween (x.val 1) (x.val 2) (x.val 3) <;>
    simp [h₁, h₂, gen2, MetricBetween] <;> rfl

open scoped Classical in
private theorem tuple_boundary4 {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    (magnitudeBoundary4 X).comp ((magnitudeChains4 X ℓ).subtype.comp (toTuple4 ℓ).toLinearMap) =
      ((magnitudeChains3 X ℓ).subtype.comp (toTuple3 ℓ).toLinearMap).comp
        ((magnitudeComplex X ℓ).d 4 3).hom := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  change magnitudeBoundary4 X ((toTuple4 ℓ) (Finsupp.single x 1)).val =
    ((magnitudeChains3 X ℓ).subtype.comp (toTuple3 ℓ).toLinearMap)
      ((magnitudeComplex X ℓ).d (3 + 1) 3 (Finsupp.single x 1))
  rw [toTuple4_single, boundary4_gen, magnitudeComplex_d_single]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, map_add, map_smul, apply_dite,
    map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, toTuple3_single]
  by_cases h₁ : MetricBetween (x.val 0) (x.val 1) (x.val 2) <;>
    by_cases h₂ : MetricBetween (x.val 1) (x.val 2) (x.val 3) <;>
    by_cases h₃ : MetricBetween (x.val 2) (x.val 3) (x.val 4) <;>
    simp [h₁, h₂, h₃, gen3, MetricBetween, sub_eq_add_neg, add_assoc] <;> rfl

private def tupleShortComplexIso {X : Type*} [MetricSpace X] (ℓ : ℝ) :
    (magnitudeComplex X ℓ).sc' 4 3 2 ≅ tupleShortComplex X ℓ :=
  ShortComplex.isoMk (toTuple4 ℓ).toModuleIso (toTuple3 ℓ).toModuleIso (toTuple2 ℓ).toModuleIso
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (LinearMap.congr_fun (tuple_boundary4 ℓ) x))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (LinearMap.congr_fun (tuple_boundary3 ℓ) x))

/-- The source quotient is linearly equivalent to the general complex's degree-three homology. -/
private def magnitudeHomology3Equiv (X : Type*) [MetricSpace X] (ℓ : ℝ) :
    MagnitudeHomology3 X ℓ ≃ₗ[ℤ] magnitudeHomology X 3 ℓ :=
  (tupleQuotientEquiv ℓ).trans
    (((tupleShortComplex X ℓ).moduleCatHomologyIso.symm ≪≫
      ShortComplex.homologyMapIso (tupleShortComplexIso ℓ).symm ≪≫
      ShortComplex.homologyMapIso
        ((magnitudeComplex X ℓ).isoSc' 4 3 2 (ChainComplex.prev ℕ 3)
          (ChainComplex.next_nat_succ 2)).symm).toLinearEquiv)

end TupleAgreement

/-- The third magnitude homology of the circle of positive radius vanishes at every length. -/
theorem subsingleton_magnitudeHomology_addCircle_three (r : ℝ) (hr : 0 < r) (ℓ : ℝ) :
    Subsingleton (magnitudeHomology (AddCircle (2 * Real.pi * r)) 3 ℓ) :=
  (magnitudeHomology3Equiv (AddCircle (2 * Real.pi * r)) ℓ).toEquiv.subsingleton_congr.mp
    (circleTuple_vanishes r hr ℓ)

end Metric

end
