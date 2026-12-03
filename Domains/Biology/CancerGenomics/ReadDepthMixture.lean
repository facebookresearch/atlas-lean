/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Probability.Independence.Basic

/-!
# Read depth in a mixture of genomes

For finite nonempty sets of genome types and intervals, let each interval have a positive
weight and each genome have a nonnegative integer number of copies of that interval. Cell
fractions are nonnegative and sum to one. When their mixture has positive weighted copy total,
a read samples individual copies with mass proportional to cell fraction times interval weight.
Projection gives interval probabilities; the histogram of any fixed number of independent reads
from this law is multinomial. Fix both the copy table and the positive interval weights. Varying
only the nonnegative unit-sum cell fractions with positive mixed total gives exactly the convex
hull of the normalized weighted columns of positive total. A zero column can have positive cell
fraction but supplies no reads. No ordering or upper copy bound is required.

Source: L. Oesper, A. Mahmoody and B. J. Raphael, *THetA: inferring intra-tumor heterogeneity
from high-throughput DNA sequencing data*, Genome Biology 14:R80 (2013), Materials and methods,
Theorem 1 and Additional file 1, §§D and G. https://doi.org/10.1186/gb-2013-14-7-r80
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.ReadDepthMixture

open Finset Convexity MeasureTheory ProbabilityTheory

/-- A copy-number profile on `m + 1` intervals and `n + 1` genome columns. Each entry counts
physical copies, and each interval has a strictly positive real sampling weight. A diploid normal
column, when present, has entry two at every interval. -/
structure Profile (m n : ℕ) where
  /-- Number of copies of an interval in one genome. Zero denotes absence. -/
  copies : Fin (m + 1) → Fin (n + 1) → ℕ
  /-- Positive weight shared by all copies of an interval. -/
  weight : Fin (m + 1) → {x : ℝ // 0 < x}

/-- On a finite nonempty interval set this raw real quotient divides each `w[j] x[j]` by their
sum. Nonnegative products with positive sum suffice for a probability vector; individual weights
may then be zero. The read model uses strictly positive interval weights and nonnegative copy
amounts of positive weighted total. At zero sum the raw result is zero, not a probability law. -/
def weightAndNormalize {m : ℕ} (w x : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  w j * x j / ∑ k, w k * x k

/-- On a finite nonempty interval set, multiplying the entire input vector by a positive scalar
does not change its normalized weighted vector. This raw quotient identity holds for arbitrary
real weights and inputs, including when their weighted sum is zero. -/
theorem weightAndNormalize_scale {m : ℕ} (w x : Fin (m + 1) → ℝ) {a : ℝ} (ha : 0 < a) :
    weightAndNormalize w (a • x) = weightAndNormalize w x := by
  funext j
  simp only [weightAndNormalize, Pi.smul_apply, smul_eq_mul, mul_left_comm (w _) a, ← mul_sum]
  exact mul_div_mul_left _ _ ha.ne'

/-- For positive interval weights on a finite nonempty interval set and a nonnegative unit-sum
input, weighting and normalizing, then weighting by the reciprocals and normalizing, recovers
the input. Both normalizations have positive denominators, even on simplex faces. -/
theorem weightAndNormalize_inverse {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : ∀ j, 0 < w j)
    (x : StdSimplex ℝ (Fin (m + 1))) :
    weightAndNormalize (fun j => (w j)⁻¹) (weightAndNormalize w x.weights) = x.weights := by
  have hpos : 0 < ∑ j, w j * x.weights j := by
    obtain ⟨i, hi, hp⟩ := (sum_pos_iff_of_nonneg (fun j _ => x.nonneg j)).mp
      (x.total_of_fintype ▸ zero_lt_one)
    exact sum_pos' (fun j _ => mul_nonneg (hw j).le (x.nonneg j)) ⟨i, hi, mul_pos (hw i) hp⟩
  have cancel (j) : (w j)⁻¹ * weightAndNormalize w x.weights j =
      x.weights j / ∑ k, w k * x.weights k := by
    simp [weightAndNormalize, ← mul_div_assoc, (hw j).ne']
  funext j
  rw [weightAndNormalize, cancel]
  simp_rw [cancel]
  rw [← sum_div, x.total_of_fintype]
  field_simp [hpos.ne']

namespace Profile

variable {m n : ℕ} (P : Profile m n)

/-- Weighted copy total of one genome column, summing positive interval weights with multiplicity
on a finite nonempty interval set. The zero column has total zero. -/
def columnTotal (h : Fin (n + 1)) : ℝ := ∑ j, (P.weight j : ℝ) * P.copies j h

/-- Mean weighted copy total across a finite nonempty set of genome types. On a finite nonempty
interval set, each copy has its interval's positive weight; cell fractions are nonnegative and
sum to one. The mean vanishes if every occupied genome has zero copies. -/
def total (μ : StdSimplex ℝ (Fin (n + 1))) : ℝ := ∑ h, μ.weights h * P.columnTotal h

/-- Physical read origins in a finite copy-number table: a genome, an interval, and an index
strictly below that genome's copy count at that interval. A missing copy creates no atom. -/
abbrev Atom := (h : Fin (n + 1)) × (j : Fin (m + 1)) × Fin (P.copies j h)

private theorem column_nonneg (h : Fin (n + 1)) : 0 ≤ P.columnTotal h :=
  sum_nonneg fun j _ => mul_nonneg (P.weight j).2.le (Nat.cast_nonneg _)

variable (μ : StdSimplex ℝ (Fin (n + 1)))

private theorem atom_sum (t : ℝ) (g : Fin (n + 1) → Fin (m + 1) → ℝ) :
    ∑ a : P.Atom, g a.1 a.2.1 * (μ.weights a.1 * (P.weight a.2.1 : ℝ) / t) =
      ∑ h, ∑ j, g h j * (μ.weights h * ((P.weight j : ℝ) * P.copies j h) / t) := by
  simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sum_congr rfl fun h _ => sum_congr rfl fun j _ => by ring

private theorem atom_nonneg (hT : 0 < P.total μ) (a : P.Atom) :
    0 ≤ μ.weights a.1 * (P.weight a.2.1 : ℝ) / P.total μ :=
  div_nonneg (mul_nonneg (μ.nonneg _) (P.weight _).2.le) hT.le

/-- Categorical law on actual copies in a finite nonempty copy-number table with positive
interval weights, nonnegative cell fractions of sum one and positive mixed total `T`. Each
existing copy in genome `h`, interval `j`, has mass `μ[h] w[j] / T`; zero fractions are allowed. -/
def atomLaw (hT : 0 < P.total μ) : PMF P.Atom :=
  PMF.ofFintype (fun a => ENNReal.ofReal (μ.weights a.1 * (P.weight a.2.1 : ℝ) / P.total μ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => P.atom_nonneg μ hT a]
    have h := P.atom_sum μ (P.total μ) (fun _ _ => 1)
    simp only [one_mul] at h
    rw [h]
    simp only [← sum_div, ← mul_sum]
    change ENNReal.ofReal (P.total μ / P.total μ) = 1
    rw [div_self hT.ne', ENNReal.ofReal_one])

private theorem fiber_mass {β : Type*} [DecidableEq β] (hT : 0 < P.total μ)
    (f : Fin (n + 1) → Fin (m + 1) → β) (b : β) :
    ((P.atomLaw μ hT).map (fun a => f a.1 a.2.1)) b = ENNReal.ofReal
      (∑ h, ∑ j, (if b = f h j then (1 : ℝ) else 0) *
        (μ.weights h * ((P.weight j : ℝ) * P.copies j h) / P.total μ)) := by
  rw [PMF.map_apply, tsum_fintype, ← P.atom_sum μ]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro a _
    split_ifs <;> simp [atomLaw]
  · intro a _
    split_ifs <;> simp [P.atom_nonneg μ hT]

/-- Interval probabilities obtained by projecting the physical-copy law. Interval weights are
positive, cell fractions are nonnegative of sum one, and the total mixed mass is positive. The
genome and interval index sets are finite and nonempty; an interval can have zero probability. -/
def intervalProb (hT : 0 < P.total μ) (j : Fin (m + 1)) : ℝ :=
  (((P.atomLaw μ hT).map (fun a => a.2.1)) j).toReal

/-- In a finite nonempty weighted copy table with strictly positive interval weights, cell
fractions nonnegative and summing to one, and positive total `T`, an interval's read probability
is its weight times its mean number of copies per cell, divided by `T`. -/
theorem intervalProb_eq (hT : 0 < P.total μ) (j : Fin (m + 1)) :
    P.intervalProb μ hT j = (P.weight j : ℝ) * (∑ h, (P.copies j h : ℝ) * μ.weights h) /
      P.total μ := by
  unfold intervalProb
  rw [P.fiber_mass μ hT (fun _ i => i)]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [ENNReal.toReal_ofReal, mul_sum, sum_div]
  · exact sum_congr rfl fun h _ => by ring
  · exact sum_nonneg fun h _ => div_nonneg
      (mul_nonneg (μ.nonneg h) (mul_nonneg (P.weight j).2.le (Nat.cast_nonneg _))) hT.le

/-- With finite nonempty sets of genome columns and intervals, positive weights, nonnegative
unit-sum cell fractions and positive mixed total, the physical interval law is obtained by
weighting and normalizing the mean copy vector. Normalization is not linear in copy number. -/
theorem intervalProb_eq_weightAndNormalize (hT : 0 < P.total μ) :
    P.intervalProb μ hT = weightAndNormalize (fun j => (P.weight j : ℝ))
      (fun j => ∑ h, (P.copies j h : ℝ) * μ.weights h) := by
  have den : ∑ j, (P.weight j : ℝ) * ∑ h, (P.copies j h : ℝ) * μ.weights h = P.total μ := by
    simp only [mul_sum, total, columnTotal]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => sum_congr rfl fun j _ => by ring
  funext j
  rw [P.intervalProb_eq, weightAndNormalize, den]

/-- On finite nonempty genome and interval sets with positive weights, nonnegative cell fractions
of sum one and positive mixed total `T`, the source genome has mass `μ[h] t[h] / T`. In
particular a zero-total column produces no reads, regardless of its cell fraction. -/
theorem atomLaw_map_fst_apply (hT : 0 < P.total μ) (h : Fin (n + 1)) :
    ((P.atomLaw μ hT).map Sigma.fst) h =
      ENNReal.ofReal (μ.weights h * P.columnTotal h / P.total μ) := by
  rw [P.fiber_mass μ hT (fun k _ => k)]
  congr 1
  rw [sum_eq_single h]
  · simp [← sum_div, ← mul_sum, columnTotal]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem interval_singleton (hT : 0 < P.total μ) (j : Fin (m + 1)) :
    ((P.atomLaw μ hT).map (fun a => a.2.1)).toMeasure.real {j} = P.intervalProb μ hT j := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- For a finite nonempty copy table with positive weights, nonnegative unit-sum cell fractions
and positive mixed read mass, every interval probability is nonnegative. -/
theorem intervalProb_nonneg (hT : 0 < P.total μ) (j : Fin (m + 1)) :
    0 ≤ P.intervalProb μ hT j := ENNReal.toReal_nonneg

/-- For a finite nonempty copy table with positive weights, nonnegative unit-sum cell fractions
and positive mixed read mass, the interval probabilities sum to one, including zero-mass cells. -/
theorem sum_intervalProb (hT : 0 < P.total μ) : ∑ j, P.intervalProb μ hT j = 1 := by
  simp_rw [← P.interval_singleton μ hT]
  simp

/-- Observed read-depth histogram of `N` physical copy origins in a finite nonempty copy table:
count how many origins project to each interval. No sampling assumptions on the input sequence. -/
def histogram {N : ℕ} (a : Fin N → P.Atom) (j : Fin (m + 1)) : ℕ := #{i | (a i).2.1 = j}

/-- Count law from `N` independent physical reads: push the product of the copy laws through
the interval histogram. The genome and interval sets are finite nonempty, weights positive,
cell fractions nonnegative of sum one, and mixed read mass positive. `N` may be zero. -/
def countLaw (hT : 0 < P.total μ) (N : ℕ) : Measure (Fin (m + 1) → ℕ) :=
  (Measure.pi (fun _ : Fin N => (P.atomLaw μ hT).toMeasure)).map P.histogram

/-- With finite nonempty genome and interval sets, positive interval weights, nonnegative cell
fractions summing to one, and positive mixed copy total, the histogram of `N` independent
physical reads has the multinomial law of the projected probabilities, including `N = 0` and
intervals absent from every occupied genome. -/
theorem countLaw_eq_multinomial (hT : 0 < P.total μ) (N : ℕ) :
    P.countLaw μ hT N = (multinomial N (P.intervalProb μ hT) (P.intervalProb_nonneg μ hT)
      (P.sum_intervalProb μ hT)).toMeasure := by
  let f : P.Atom → Fin (m + 1) := fun a => a.2.1
  let ν := (P.atomLaw μ hT).toMeasure
  let π := ((P.atomLaw μ hT).map f).toMeasure
  have hf : Measurable f := by
    intro s _
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro h
    change MeasurableSet ((Sigma.mk h) ⁻¹' (f ⁻¹' s))
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet ((fun _ : Fin (P.copies j h) => j) ⁻¹' s)
    exact MeasurableSet.of_discrete
  have hfLaw : HasLaw f π ν := ⟨hf.aemeasurable, PMF.toMeasure_map f _ hf⟩
  have hi := iIndepFun_pi (μ := fun _ : Fin N => ν) (X := fun _ => f) (fun _ => hf.aemeasurable)
  have h := hi.hasLaw_fin_histogram (fun i => hfLaw.comp
    (measurePreserving_eval (fun _ : Fin N => ν) i).hasLaw)
  have he : (fun j => π.real {j}) = P.intervalProb μ hT := funext (P.interval_singleton μ hT)
  change (Measure.pi (fun _ : Fin N => ν)).map (fun ω c => #{i | f (ω i) = c}) = _
  simpa only [he, Function.comp_apply, Function.eval] using h.map_eq

/-- Two finite nonempty copy tables on the same intervals may have different genome counts.
Each has positive interval weights, nonnegative unit-sum cell fractions and positive mixed total.
If their interval probabilities agree, then for every common sample size `N`, sampling `N` reads
independently from each profile's own copy law gives the same whole interval-count law. -/
theorem countLaw_eq_of_intervalProb_eq {n' : ℕ} (Q : Profile m n')
    (η : StdSimplex ℝ (Fin (n' + 1))) (hT : 0 < P.total μ) (hU : 0 < Q.total η)
    (he : P.intervalProb μ hT = Q.intervalProb η hU) (N : ℕ) :
    P.countLaw μ hT N = Q.countLaw η hU N := by
  simp only [countLaw_eq_multinomial, he]

/-- For `N` independent reads from a finite nonempty copy table with positive weights,
nonnegative unit-sum cell fractions and positive mixed total, each count vector has its
multinomial mass, zero if its total differs from `N` or a positive count has zero probability. -/
theorem countLaw_real_singleton (hT : 0 < P.total μ) (N : ℕ) (x : Fin (m + 1) → ℕ) :
    (P.countLaw μ hT N).real {x} = multinomialReal N (P.intervalProb μ hT) x := by
  rw [countLaw_eq_multinomial, measureReal_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), multinomial_apply,
    ENNReal.toReal_ofReal (multinomialReal_nonneg (P.intervalProb_nonneg μ hT) x)]

/-- With finite nonempty interval and genome sets, positive weights, nonnegative unit-sum cell
fractions and positive mixed total, the histogram of zero physical reads is deterministically
the zero count vector, irrespective of the interval probabilities. -/
theorem countLaw_zero (hT : 0 < P.total μ) : P.countLaw μ hT 0 = Measure.dirac 0 := by
  have he : (P.histogram : (Fin 0 → P.Atom) → _) = fun _ => 0 := by
    funext a j
    simp [histogram]
  rw [countLaw, he]
  simp

/-- For `N` independent reads from finite nonempty genome and interval sets, with positive
weights, nonnegative unit-sum cell fractions and positive mixed total, the mean interval count
under the histogram law is `N` times the interval probability. The sum covers its finite support. -/
theorem sum_mul_countLaw_real (hT : 0 < P.total μ) (N : ℕ) (i : Fin (m + 1)) :
    ∑ x ∈ piAntidiag univ N, (x i : ℝ) * (P.countLaw μ hT N).real {x} =
      N * P.intervalProb μ hT i := by
  simp_rw [countLaw_real_singleton]
  exact sum_mul_multinomialReal (P.sum_intervalProb μ hT) (P.intervalProb_nonneg μ hT) i

/-- For `N` independent reads from finite nonempty genome and interval sets, with positive
weights, nonnegative unit-sum cell fractions and positive mixed total, the covariance of two
distinct interval counts is `-N pᵢ pⱼ`. This is zero for `N = 0` or a zero-probability cell. -/
theorem sum_covariance_countLaw_real_of_ne (hT : 0 < P.total μ) (N : ℕ)
    (i j : Fin (m + 1)) (hij : i ≠ j) :
    ∑ x ∈ piAntidiag univ N, ((x i : ℝ) - N * P.intervalProb μ hT i) *
      ((x j : ℝ) - N * P.intervalProb μ hT j) * (P.countLaw μ hT N).real {x} =
      -(N : ℝ) * P.intervalProb μ hT i * P.intervalProb μ hT j := by
  simp_rw [countLaw_real_singleton]
  rw [sum_covariance_multinomialReal (P.sum_intervalProb μ hT) (P.intervalProb_nonneg μ hT)]
  simp [hij, mul_assoc]

/-- In a finite nonempty integer copy table with positive interval weights, normalize only a
column of strictly positive weighted total. Its coordinates are weighted copy counts divided
by that total; a zero column has no such normalized point. -/
def normalizedColumn (h : {h // 0 < P.columnTotal h}) (j : Fin (m + 1)) : ℝ :=
  (P.weight j : ℝ) * P.copies j h / P.columnTotal h

private theorem sum_positive_columns (f : Fin (n + 1) → ℝ)
    (hf : ∀ h, ¬ 0 < P.columnTotal h → f h = 0) :
    ∑ h, f h = ∑ h : {h // 0 < P.columnTotal h}, f h := by
  classical
  let S := univ.filter (fun h => 0 < P.columnTotal h)
  calc ∑ h, f h = ∑ h ∈ S, f h := (sum_subset (subset_univ S) fun h _ hn =>
          hf h (by simpa [S] using hn)).symm
    _ = _ := sum_subtype S (by simp [S]) f

private theorem interval_as_sum (hT : 0 < P.total μ) (j : Fin (m + 1)) :
    P.intervalProb μ hT j = ∑ h, μ.weights h * ((P.weight j : ℝ) * P.copies j h) / P.total μ := by
  rw [intervalProb_eq, mul_sum, sum_div]
  exact sum_congr rfl fun h _ => by ring

private theorem coordinate_zero {h : Fin (n + 1)} (hz : ¬ 0 < P.columnTotal h) (j : Fin (m + 1)) :
    (P.weight j : ℝ) * P.copies j h = 0 :=
  le_antisymm ((single_le_sum (f := fun i => (P.weight i : ℝ) * P.copies i h)
    (fun i _ => mul_nonneg (P.weight i).2.le (Nat.cast_nonneg _))
    (mem_univ j)).trans (not_lt.mp hz))
    (mul_nonneg (P.weight j).2.le (Nat.cast_nonneg _))

private theorem source_sum (hT : 0 < P.total μ) :
    ∑ h : {h // 0 < P.columnTotal h}, μ.weights h * P.columnTotal h / P.total μ = 1 := by
  rw [← P.sum_positive_columns (fun h => μ.weights h * P.columnTotal h / P.total μ), ← sum_div]
  · exact div_self hT.ne'
  intro h hz
  simp [le_antisymm (not_lt.mp hz) (P.column_nonneg h)]

/-- For a finite nonempty copy table with positive interval weights and nonnegative unit-sum
cell fractions of positive mixed total `T`, the projected probability vector is a convex
combination of the normalized weighted columns of positive total. Their read-origin coefficients
are `μ[h] t[h] / T` and may vanish. -/
theorem intervalProb_eq_combination (hT : 0 < P.total μ) :
    P.intervalProb μ hT = ∑ h : {h // 0 < P.columnTotal h},
      (μ.weights h * P.columnTotal h / P.total μ) • P.normalizedColumn h := by
  funext j
  rw [P.interval_as_sum, P.sum_positive_columns, Finset.sum_apply j _
    (fun h : {h // 0 < P.columnTotal h} =>
      (μ.weights h * P.columnTotal h / P.total μ) • P.normalizedColumn h)]
  · refine sum_congr rfl fun h _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, normalizedColumn]
    field_simp [h.property.ne', hT.ne']
  · intro h hz
    simp [P.coordinate_zero hz j]

/-- Fix a nonnegative integer copy table on finite nonempty genome and interval sets and fix
strictly positive interval weights. Any nonnegative unit-sum read shares on positive-total
columns are realized by nonnegative unit-sum cell fractions with positive mixed total: divide
those shares by their column totals, set zero elsewhere, and renormalize. This constructs one
witness; it does not recover an original cell fraction on a zero-total column. -/
theorem exists_cellFractions (readShare : StdSimplex ℝ {h // 0 < P.columnTotal h}) :
    ∃ (η : StdSimplex ℝ (Fin (n + 1))) (hT : 0 < P.total η),
      (∀ h, P.columnTotal h = 0 → η.weights h = 0) ∧
      (∀ h : {h // 0 < P.columnTotal h},
        η.weights h * P.columnTotal h / P.total η = readShare.weights h) ∧
      P.intervalProb η hT = ∑ h, readShare.weights h • P.normalizedColumn h := by
  classical
  let d (h : Fin (n + 1)) := if hh : 0 < P.columnTotal h then
    readShare.weights ⟨h, hh⟩ / P.columnTotal h else 0
  have hd (h) : 0 ≤ d h := by
    dsimp [d]
    split_ifs with hp
    · exact div_nonneg (readShare.nonneg _) hp.le
    · exact le_rfl
  have hdt : ∑ h, d h * P.columnTotal h = 1 := by
    rw [P.sum_positive_columns]
    · convert readShare.total_of_fintype using 1
      apply sum_congr rfl
      intro h _
      simp [d, h.property, h.property.ne']
    · intro h hh
      simp [d, hh]
  have hZ : 0 < ∑ h, d h := by
    obtain ⟨h, hh, hp⟩ := (sum_pos_iff_of_nonneg (fun h _ =>
      mul_nonneg (hd h) (P.column_nonneg h))).mp (hdt ▸ zero_lt_one)
    exact sum_pos' (fun i _ => hd i) ⟨h, hh, (pos_of_mul_pos_left hp (P.column_nonneg h))⟩
  let η := StdSimplex.ofWeights (fun h => d h / ∑ k, d k)
    (fun h => div_nonneg (hd h) hZ.le) (by rw [← sum_div, div_self hZ.ne'])
  have hT : P.total η = 1 / ∑ h, d h := by
    unfold total
    simp only [η, StdSimplex.ofWeights_weights, div_mul_eq_mul_div, ← sum_div, hdt]
  have hp : 0 < P.total η := hT ▸ one_div_pos.mpr hZ
  have origin (h : {h // 0 < P.columnTotal h}) :
      η.weights h * P.columnTotal h / P.total η = readShare.weights h := by
    have dh : d h = readShare.weights h / P.columnTotal h := by simp [d, h.property]
    rw [hT]
    simp only [η, StdSimplex.ofWeights_weights, dh]
    field_simp [h.property.ne', hZ.ne']
  refine ⟨η, hp, ?_, origin, ?_⟩
  · intro h hh
    simp [η, d, hh]
  · rw [P.intervalProb_eq_combination η hp]
    simp_rw [origin]

/-- Fix a nonnegative integer copy table and strictly positive interval weights on finite
nonempty genome and interval sets. As nonnegative unit-sum cell fractions vary over mixtures
of positive weighted total, the interval probability vectors form exactly the convex hull of
the weighted columns divided by their own strictly positive totals. Zero-total columns give no
vertices; an entirely zero table has empty image, not a uniform law. -/
theorem attainable_eq_convexHull :
    {p | ∃ (η : StdSimplex ℝ (Fin (n + 1))) (hT : 0 < P.total η), P.intervalProb η hT = p} =
      convexHull ℝ (Set.range P.normalizedColumn) := by
  classical
  ext p
  constructor
  · rintro ⟨η, hT, rfl⟩
    exact mem_convexHull_of_exists_fintype _ P.normalizedColumn
      (fun h => div_nonneg (mul_nonneg (η.nonneg _) h.property.le) hT.le) (P.source_sum η hT)
      (fun h => Set.mem_range_self h) (P.intervalProb_eq_combination η hT).symm
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s, w, hw, hs, rfl⟩
    let v h := if h ∈ s then w h else 0
    have hv (h) : 0 ≤ v h := by
      by_cases hh : h ∈ s <;> simp [v, hh, hw]
    have h1 : ∑ h, v h = 1 := by simpa [v, sum_ite_mem] using hs
    obtain ⟨η, hT, _, _, he⟩ := P.exists_cellFractions (StdSimplex.ofWeights v hv h1)
    refine ⟨η, hT, he.trans ?_⟩
    rw [s.affineCombination_eq_linear_combination _ _ hs]
    simp [v, ite_smul, sum_ite_mem]

end Profile
end Domains.Biology.CancerGenomics.ReadDepthMixture
