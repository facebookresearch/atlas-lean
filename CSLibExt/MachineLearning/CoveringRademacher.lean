/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RademacherComplexity
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Single-scale covering bound for Rademacher complexity

For a set `A` of value vectors on a sample of size `n`, the empirical Rademacher
complexity is bounded through a finite proper cover: every point of `A` is close to a
centre, so the complexity is at most the covering radius plus the complexity of the finite
centre set, which Massart's finite-class lemma bounds by the norm bound times the root of
twice the log of the cover size over `n`.

The covering number is the Mathlib proper covering number (`Metric.coveringNumber`) of the
Euclidean image of `A` at radius `α √n`, so a later chaining argument can reuse this API.
A proper cover has its centres inside the covered set.

Primary source: M. Telgarsky, *Deep learning theory* lecture notes, version 2021-10-27,
Section 15, Definition 15.1 (proper cover and covering number) and Theorem 15.1
(single-scale bound). The Atlas complexity is the unnormalized quantity divided by `n`, so
the divided bound is `r / √n + B * √(2 * log V.ncard) / n`; with empirical `L2`
radius `α`, empirical `L2` norm at most a nonnegative bound `b` (the average of
squared coordinates at most `b ^ 2`), and `N` any natural upper bound on the
empirical covering number at scale `α`, the bound is `α + b * √(2 * log N / n)`,
and with empirical `L2` norm at most one this is `α + √(2 * log N / n)`. Shalev-Shwartz
and Ben-David, Chapter 27, is a cross-check only: it states no standalone single-scale
lemma and uses improper covers.

Main results:

* `rademacherComplexity_le_of_finiteCover`: the finite-cover form.
* `rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le`: the general
  covering-number form.
* `rademacherComplexity_le_add_sqrt_log_coveringNumber`: the covering-number form, a
  corollary of the general covering-number form.
* `rademacherComplexity_sampleValues_le_of_le`: the general function-class form.
* `rademacherComplexity_sampleValues_le`: the function-class form, a corollary of the
  general function-class form.
* `sqrt_mul_empiricalL2Dist`: the empirical-distance bridge.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Rademacher

open Real
open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype (rademacherSign card_sign_vectors
  norm_rademacherSign)
open scoped NNReal

variable {n : ℕ}

/-- The empirical `L2` distance between two value vectors: the square root of the mean
squared coordinate difference. -/
noncomputable def empiricalL2Dist (a b : Fin n → ℝ) : ℝ := √((n : ℝ)⁻¹ * ∑ i, (a i - b i) ^ 2)

/-- The value vectors of a function class `F` on a fixed sample `S`: one vector
`(f (S 0), …, f (S (n - 1)))` per function `f ∈ F`. -/
def sampleValues {Z : Type*} (F : Set (Z → ℝ)) (S : Fin n → Z) : Set (Fin n → ℝ) :=
  (fun f i => f (S i)) '' F

/-- The empirical covering number of `A` at scale `α`: the Mathlib proper covering number
of the Euclidean image of `A` at radius `α √n`. The cover is proper, with centres inside
the set, matching the primary source definition. The radius `α √n` is the Euclidean form
of the empirical radius `α` by `sqrt_mul_empiricalL2Dist`. -/
noncomputable def empiricalCoveringNumber (α : ℝ≥0) (A : Set (Fin n → ℝ)) : ℕ∞ :=
  Metric.coveringNumber (α * NNReal.sqrt n) (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n)))

/-- Cauchy-Schwarz bound on one sign correlation: the correlation of the signs with a
vector is at most `√n` times the Euclidean norm of the vector. -/
private lemma signCorr_le_sqrt_mul {n : ℕ} (ε : Fin n → Bool) (d : Fin n → ℝ) :
    signCorr ε d ≤ √↑n * √(∑ i, d i ^ 2) := by
  have hsq1 : ∀ i : Fin n, rademacherSign ℝ ε i ^ 2 = 1 := by
    intro i
    have hnorm := norm_rademacherSign (𝕜 := ℝ) ε i
    rw [Real.norm_eq_abs] at hnorm
    rw [← sq_abs, hnorm, one_pow]
  have hsum1 : (∑ i : Fin n, rademacherSign ℝ ε i ^ 2) = ↑n := by
    simp only [hsq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => rademacherSign ℝ ε i) (fun i => d i)
  rw [hsum1] at hCS
  exact hCS

/-- **Single-scale bound, finite-cover form**: if `V ⊆ A` is finite and every point of `A`
is within Euclidean distance `r` of `V`, while every point of `A` has Euclidean norm at
most `B`, with both the radius and the norm bound nonnegative, then the complexity is at
most `r / √n` plus `B` times the root of twice the log of the size of `V`, over `n`. The
radius must be nonnegative: the empty set has complexity zero and is vacuously covered,
and since the logarithm of zero is zero the empty case then holds. -/
theorem rademacherComplexity_le_of_finiteCover {A V : Set (Fin n → ℝ)} {r B : ℝ}
    (hV : V.Finite) (hVA : V ⊆ A) (hr : 0 ≤ r)
    (hcov : ∀ a ∈ A, ∃ b ∈ V, √(∑ i, (a i - b i) ^ 2) ≤ r)
    (hB : 0 ≤ B) (hnorm : ∀ a ∈ A, ∑ i, a i ^ 2 ≤ B ^ 2) :
    rademacherComplexity A ≤ r / √n + B * √(2 * log V.ncard) / n
  := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · have hV0 : V = ∅ := Set.subset_empty_iff.mp hVA
      simp only [hV0, rademacherComplexity, supCorr, Set.image_empty, Real.sSup_empty,
        Finset.sum_const_zero, mul_zero, Set.ncard_empty, Nat.cast_zero, Real.log_zero,
        Real.sqrt_zero, zero_div, add_zero]
      exact div_nonneg hr (Real.sqrt_nonneg _)
    · have hVne : V.Nonempty := by
        obtain ⟨a, ha⟩ := hAne
        obtain ⟨b, hb, -⟩ := hcov a ha
        exact ⟨b, hb⟩
      have hε : ∀ ε : Fin n → Bool, supCorr A ε ≤ supCorr V ε + √↑n * r := by
        intro ε
        refine csSup_le (hAne.image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hbr⟩ := hcov a ha
        have hdecomp : b + (a - b) = a := by
          ext i
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        have hsplit : signCorr ε a = signCorr ε b + signCorr ε (a - b) := by
          have h := signCorr_add ε b (a - b)
          rw [hdecomp] at h
          exact h
        have hbd : BddAbove (signCorr ε '' V) := (hV.image (signCorr ε)).bddAbove
        have hcent : signCorr ε b ≤ supCorr V ε := le_csSup hbd ⟨b, hb, rfl⟩
        have hgap : signCorr ε (a - b) ≤ √↑n * r := by
          have hCS := signCorr_le_sqrt_mul ε (a - b)
          have hle : √(∑ i, ((a - b) i) ^ 2) ≤ r := by
            have hsum : ∑ i, ((a - b) i) ^ 2 = ∑ i, (a i - b i) ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]
            rw [hsum]
            exact hbr
          calc signCorr ε (a - b) ≤ √↑n * √(∑ i, ((a - b) i) ^ 2) := hCS
            _ ≤ √↑n * r := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
        rw [hsplit]
        exact add_le_add hcent hgap
      have hsum : ∑ ε, supCorr A ε ≤ ∑ ε, supCorr V ε + (2 : ℝ) ^ n * (√↑n * r) := by
        have hle := Finset.sum_le_sum (fun ε (_ : ε ∈ Finset.univ) => hε ε)
        rw [Finset.sum_add_distrib] at hle
        have hcard : ∑ _ε : Fin n → Bool, (√↑n * r) = (2 : ℝ) ^ n * (√↑n * r) := by
          rw [Finset.sum_const, Finset.card_univ, card_sign_vectors, nsmul_eq_mul]
          norm_cast
        rwa [hcard] at hle
      have hc : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hcne : ((2 : ℝ) ^ n) ≠ 0 := hc.ne'
      have hn_inv_nonneg : (0 : ℝ) ≤ (↑n)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
      have hc_inv_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := inv_nonneg.mpr hc.le
      have hexpand : (↑n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
          (∑ ε, supCorr V ε + (2 : ℝ) ^ n * (√↑n * r))) =
          (↑n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr V ε) + (↑n)⁻¹ * (√↑n * r) := by
        have h1 : ((2 : ℝ) ^ n)⁻¹ * (∑ ε, supCorr V ε + (2 : ℝ) ^ n * (√↑n * r)) =
            ((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr V ε + (√↑n * r) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
        rw [h1, mul_add]
      have hM := rademacherComplexity_le_of_finite hV hVne hB
        (fun b hb => hnorm b (hVA hb))
      have hscale : (↑n)⁻¹ * (√↑n * r) = r / √↑n := by
        by_cases hn0 : n = 0
        · subst hn0
          simp
        · have hnR : (0 : ℝ) < ↑n := by exact_mod_cast Nat.pos_of_ne_zero hn0
          have hne : √↑n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
          have hsq : √↑n * √↑n = ↑n := Real.mul_self_sqrt (Nat.cast_nonneg n)
          rw [eq_div_iff hne]
          have h2 : ((↑n)⁻¹ * (√↑n * r)) * √↑n = ((↑n)⁻¹ * (√↑n * √↑n)) * r := by
            ring
          rw [h2, hsq, inv_mul_cancel₀ hnR.ne', one_mul]
      have hstep : rademacherComplexity A ≤
          rademacherComplexity V + (↑n)⁻¹ * (√↑n * r) := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum hc_inv_nonneg) hn_inv_nonneg
        unfold rademacherComplexity
        rw [← hexpand]
        exact hmul
      calc rademacherComplexity A
          ≤ rademacherComplexity V + (↑n)⁻¹ * (√↑n * r) := hstep
        _ = rademacherComplexity V + r / √↑n := by rw [hscale]
        _ ≤ B * √(2 * log V.ncard) / n + r / √↑n := add_le_add_left hM _
        _ = r / √↑n + B * √(2 * log V.ncard) / n := add_comm _ _

/-- The Euclidean distance of the images is `√n` times the empirical `L2` distance, for
every sample size including zero. -/
theorem sqrt_mul_empiricalL2Dist (a b : Fin n → ℝ) :
    √n * empiricalL2Dist a b = dist (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  := by
  unfold empiricalL2Dist
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]
  change √↑n * √((↑n)⁻¹ * ∑ i, (a i - b i) ^ 2) = √(∑ i, (a i - b i) ^ 2)
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  congr 1
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hnR : (0 : ℝ) < ↑n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnne : (↑n : ℝ) ≠ 0 := hnR.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hnne, one_mul]

/-- **Single-scale bound, general covering-number form**: for a set of empirical `L2` norm
at most `B`, with `B` nonnegative, the complexity is at most `α + B * √(2 * log N / n)`,
where `N` is any natural upper bound on the empirical covering number of the vector set
at scale `α`. Scale zero is allowed; at sample size zero the complexity is zero and the
root-log term vanishes by the division-by-zero convention, but the scale term remains, so
the bound reads zero at most the scale. -/
theorem rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le
    {A : Set (Fin n → ℝ)} {α : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hnorm : ∀ a ∈ A, (n : ℝ)⁻¹ * ∑ i, a i ^ 2 ≤ B ^ 2) {N : ℕ}
    (hN : empiricalCoveringNumber α A ≤ N) :
    rademacherComplexity A ≤ α + B * √(2 * log N / n)
  := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [rademacherComplexity, Nat.cast_zero, inv_zero, zero_mul, div_zero,
        Real.sqrt_zero, mul_zero, add_zero]
      exact NNReal.coe_nonneg α
    · have hnR : (0 : ℝ) < ↑n := by exact_mod_cast hn
      have hnne : (↑n : ℝ) ≠ 0 := hnR.ne'
      set E : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' A with hE
      have hNle : Metric.coveringNumber (α * NNReal.sqrt n) E ≤ ↑N := by
        rw [hE]
        exact hN
      have hNtop : Metric.coveringNumber (α * NNReal.sqrt n) E ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top N) hNle
      have htoNat : (Metric.coveringNumber (α * NNReal.sqrt n) E).toNat ≤ N :=
        ENat.toNat_le_toNat hNle (ENat.natCast_ne_top N)
      obtain ⟨C, hCsub, hCfin, hCcov, hCenc⟩ :=
        Metric.exists_set_encard_eq_coveringNumber hNtop
      have hpre : ∀ c : ↥C, ∃ a : Fin n → ℝ, a ∈ A ∧ WithLp.toLp 2 a = ↑c := by
        intro c
        have hc := hCsub c.2
        rw [hE] at hc
        obtain ⟨a, ha, hca⟩ := hc
        exact ⟨a, ha, hca⟩
      choose g hgA hgc using hpre
      set V : Set (Fin n → ℝ) := (fun c : ↥C => g c) '' Set.univ with hV
      have hfinC : Finite ↥C := Set.finite_coe_iff.mpr hCfin
      have hVfin : V.Finite := by
        rw [hV]
        exact Set.finite_univ.image _
      have hVA : V ⊆ A := by
        rintro _ ⟨c, -, rfl⟩
        exact hgA c
      have himg : WithLp.toLp 2 '' V = C := by
        ext x
        constructor
        · intro hx
          rw [hV] at hx
          obtain ⟨b, ⟨c, -, rfl⟩, rfl⟩ := hx
          rw [hgc c]
          exact c.2
        · intro hx
          rw [hV]
          exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩, hgc ⟨x, hx⟩⟩
      have henc : V.encard = C.encard := by
        have h1 : (WithLp.toLp 2 '' V).encard = V.encard :=
          (WithLp.toLp_injective 2).injOn.encard_image
        rw [himg] at h1
        exact h1.symm
      have hVcard : V.ncard =
          (Metric.coveringNumber (α * NNReal.sqrt n) E).toNat := by
        rw [Set.ncard_def, henc, hCenc]
      have hnn : (0 : ℝ) ≤ ↑(α * NNReal.sqrt n) := by positivity
      have hcovT : ∀ a ∈ A, ∃ b ∈ V,
          √(∑ i, (a i - b i) ^ 2) ≤ ↑(α * NNReal.sqrt n) := by
        intro a ha
        have hmem : WithLp.toLp 2 a ∈ E := by
          rw [hE]
          exact ⟨a, ha, rfl⟩
        obtain ⟨c, hcC, hce⟩ := hCcov hmem
        have hcV : c ∈ WithLp.toLp 2 '' V := by
          rw [himg]
          exact hcC
        obtain ⟨b, hbV, hbc⟩ := hcV
        refine ⟨b, hbV, ?_⟩
        have hed : edist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤
            ↑(α * NNReal.sqrt n) := by
          rw [hbc]
          exact hce
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
        have hdist : dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤
            ↑(α * NNReal.sqrt n) :=
          (ENNReal.ofReal_le_ofReal_iff hnn).mp hed
        rw [EuclideanSpace.dist_eq] at hdist
        simp only [Real.dist_eq, sq_abs] at hdist
        exact hdist
      have hnormT : ∀ a ∈ A, ∑ i, a i ^ 2 ≤ (B * √↑n) ^ 2 := by
        intro a ha
        have h := hnorm a ha
        have hSn : ∑ i, a i ^ 2 ≤ ↑n * B ^ 2 := by
          have h2 : (↑n) * ((↑n)⁻¹ * ∑ i, a i ^ 2) ≤ (↑n) * B ^ 2 :=
            mul_le_mul_of_nonneg_left h hnR.le
          rw [← mul_assoc, mul_inv_cancel₀ hnne, one_mul] at h2
          exact h2
        have hsq : (B * √↑n) ^ 2 = ↑n * B ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
        rw [hsq]
        exact hSn
      have hT1 := rademacherComplexity_le_of_finiteCover (r := ↑(α * NNReal.sqrt n))
        (B := B * √↑n) hVfin hVA hnn hcovT (mul_nonneg hB (Real.sqrt_nonneg _)) hnormT
      have hr_eq : (↑(α * NNReal.sqrt n) : ℝ) = ↑α * √↑n := by
        rw [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast]
      have hne : √↑n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
      have hdiv : (↑(α * NNReal.sqrt n) : ℝ) / √↑n = ↑α := by
        rw [hr_eq]
        field_simp
      have hlogN : (0 : ℝ) ≤ Real.log ↑N := by
        rcases Nat.eq_zero_or_pos N with h0 | hpos
        · simp [h0]
        · exact Real.log_nonneg (by exact_mod_cast hpos)
      have hY : (0 : ℝ) ≤ 2 * Real.log ↑N :=
        mul_nonneg (by norm_num) hlogN
      have hbase : √↑n * √(2 * Real.log ↑N) / ↑n =
          √(2 * Real.log ↑N / ↑n) := by
        have e1 : (0 : ℝ) ≤ √↑n * √(2 * Real.log ↑N) / ↑n :=
          div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hnR.le
        have e2 : (√↑n * √(2 * Real.log ↑N) / ↑n) ^ 2 =
            2 * Real.log ↑N / ↑n := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hY]
          field_simp
        have hX : √(2 * Real.log ↑N / ↑n) =
            √↑n * √(2 * Real.log ↑N) / ↑n := by
          rw [← e2, Real.sqrt_sq e1]
        exact hX.symm
      have heq : B * √↑n * √(2 * Real.log ↑N) / ↑n =
          B * √(2 * Real.log ↑N / ↑n) := by
        rw [← hbase]
        ring
      have hlog : Real.log ↑(Metric.coveringNumber (α * NNReal.sqrt n) E).toNat ≤
          Real.log ↑N := by
        rcases Nat.eq_zero_or_pos
            (Metric.coveringNumber (α * NNReal.sqrt n) E).toNat with h0 | hpos
        · simp only [h0, Nat.cast_zero, Real.log_zero]
          exact hlogN
        · have hpos' : (0 : ℝ) <
              ((Metric.coveringNumber (α * NNReal.sqrt n) E).toNat : ℝ) := by
            exact_mod_cast hpos
          exact Real.log_le_log hpos' (by exact_mod_cast htoNat)
      have hYle : √(2 * Real.log ↑(Metric.coveringNumber (α * NNReal.sqrt n) E).toNat) ≤
          √(2 * Real.log ↑N) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog (by norm_num))
      rw [hVcard, hdiv] at hT1
      refine hT1.trans ?_
      rw [← heq]
      refine add_le_add_right ?_ _
      rw [div_le_div_iff_of_pos_right hnR]
      exact mul_le_mul_of_nonneg_left hYle (mul_nonneg hB (Real.sqrt_nonneg _))

/-- **Single-scale bound, covering-number form**: for a set of empirical `L2` norm at most
one, the complexity is at most `α` plus the root of twice the log covering number over `n`.
The covering number must not be infinite, since the extended-natural `toNat` function sends
infinity to zero and the claim would otherwise be false. Scale zero is allowed and reduces
to Massart's lemma; at sample size zero the complexity is zero and the root-log term
vanishes by the division-by-zero convention, but the scale term remains, so the bound reads
zero at most the scale. -/
theorem rademacherComplexity_le_add_sqrt_log_coveringNumber {A : Set (Fin n → ℝ)} {α : ℝ≥0}
    (hnorm : ∀ a ∈ A, (n : ℝ)⁻¹ * ∑ i, a i ^ 2 ≤ 1)
    (hN : empiricalCoveringNumber α A ≠ ⊤) :
    rademacherComplexity A ≤ α + √(2 * log (empiricalCoveringNumber α A).toNat / n)
  := by
    have h := rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le (B := 1)
      (N := (empiricalCoveringNumber α A).toNat) (by norm_num)
      (fun a ha => by simpa using hnorm a ha) (by rw [ENat.natCast_toNat hN])
    simpa using h

/-- **Single-scale bound for function classes, general form**: the general covering-number
form applied to the value vectors of a class of functions bounded by `B` in absolute value
on the sample, with `B` nonnegative. The complexity is at most `α + B * √(2 * log N / n)`,
where `N` is any natural upper bound on the empirical covering number of the sample-value
set at scale `α`. -/
theorem rademacherComplexity_sampleValues_le_of_le {Z : Type*} {F : Set (Z → ℝ)}
    {S : Fin n → Z} {α : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ f ∈ F, ∀ i, |f (S i)| ≤ B) {N : ℕ}
    (hN : empiricalCoveringNumber α (sampleValues F S) ≤ N) :
    rademacherComplexity (sampleValues F S) ≤ α + B * √(2 * log N / n)
  := by
    refine rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le hB
      (fun a ha => ?_) hN
    obtain ⟨f, hf, rfl⟩ := ha
    change (↑n)⁻¹ * ∑ i, f (S i) ^ 2 ≤ B ^ 2
    have h1 : ∀ i, f (S i) ^ 2 ≤ B ^ 2 := by
      intro i
      have h := hF f hf i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hsum : ∑ i, f (S i) ^ 2 ≤ ↑n * B ^ 2 := by
      calc ∑ i, f (S i) ^ 2 ≤ ∑ _i : Fin n, B ^ 2 :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = ↑n * B ^ 2 := by simp
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, inv_zero, zero_mul]
      positivity
    · have hnR : (0 : ℝ) < ↑n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      calc (↑n)⁻¹ * ∑ i, f (S i) ^ 2 ≤ (↑n)⁻¹ * (↑n * B ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnR.le)
        _ = B ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]

/-- **Single-scale bound for function classes**: the covering-number form applied to the
value vectors of a class of functions bounded by one in absolute value on the sample. As
above, the covering number must be finite, scale zero reduces to Massart's lemma, and at
the empty sample the complexity is zero and the root-log term is zero, so the bound reads
zero at most the scale. -/
theorem rademacherComplexity_sampleValues_le {Z : Type*} {F : Set (Z → ℝ)} {S : Fin n → Z}
    {α : ℝ≥0} (hF : ∀ f ∈ F, ∀ i, |f (S i)| ≤ 1)
    (hN : empiricalCoveringNumber α (sampleValues F S) ≠ ⊤) :
    rademacherComplexity (sampleValues F S) ≤
      α + √(2 * log (empiricalCoveringNumber α (sampleValues F S)).toNat / n)
  := by
    have h := rademacherComplexity_sampleValues_le_of_le (B := 1)
      (N := (empiricalCoveringNumber α (sampleValues F S)).toNat) (by norm_num)
      (fun f hf i => hF f hf i) (by rw [ENat.natCast_toNat hN])
    simpa using h

end Cslib.MachineLearning.Rademacher
