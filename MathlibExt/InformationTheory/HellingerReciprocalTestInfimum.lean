/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
public import MathlibExt.Probability.BhattacharyyaCoeff

open scoped BigOperators ENNReal
open Real Set
open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)

namespace InformationTheory

noncomputable section

private lemma reciprocal_gap {u v h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 < h) :
    (u*h + v/h - 2*sqrt (u*v))*h = (sqrt u*h - sqrt v)^2 := by
  rw [Real.sqrt_mul hu]
  calc
    _ = u*h^2 + v - 2*sqrt u*sqrt v*h := by
      linear_combination div_mul_cancel₀ v hh.ne'
    _ = _ := by
      have e := congrArg (fun z : ℝ => z*h^2) (Real.sq_sqrt hu)
      nlinarith only [e, Real.sq_sqrt hv]

private lemma reciprocal_le {u v h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 < h) :
    2*sqrt (u*v) ≤ u*h + v/h := by
  by_contra! hbad
  have he := mul_neg_of_neg_of_pos (sub_neg.mpr hbad) hh
  rw [reciprocal_gap hu hv hh] at he
  exact (not_lt_of_ge (sq_nonneg _)) he

private lemma reciprocal_eq {u v h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 < h) :
    u*h + v/h = 2*sqrt (u*v) ↔ sqrt u*h = sqrt v := by
  constructor
  · intro he
    have hz : (sqrt u*h - sqrt v)^2 = 0 := by
      rw [← reciprocal_gap hu hv hh, he, sub_self, zero_mul]
    exact sub_eq_zero.mp (by simpa using hz)
  · intro he
    have hz := reciprocal_gap hu hv hh
    rw [he, sub_self] at hz
    have hz' : (u*h + v/h - 2*sqrt (u*v))*h = 0 := by simpa using hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hh.ne')

-- At common atoms the exact optimizer is available. At a singular atom
-- choose η or its reciprocal, according to which law charges the atom.
private def trial (u v η : ℝ) : ℝ :=
  if u = 0 then η⁻¹ else if v = 0 then η else sqrt v / sqrt u

private lemma trial_bound {u v η : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 < η) :
    0 < trial u v η ∧
      u * trial u v η + v / trial u v η ≤ 2*sqrt (u*v) + η*(u+v) := by
  by_cases hu₀ : u = 0
  · subst u
    simp [trial, inv_pos.mpr hη, div_inv_eq_mul, mul_comm]
  by_cases hv₀ : v = 0
  · subst v
    simp [trial, hu₀, hη, mul_comm]
  have hsu := Real.sqrt_pos.mpr (lt_of_le_of_ne hu (Ne.symm hu₀))
  have hsv := Real.sqrt_pos.mpr (lt_of_le_of_ne hv (Ne.symm hv₀))
  have ht : 0 < trial u v η := by
    simpa [trial, hu₀, hv₀] using div_pos hsv hsu
  refine ⟨ht, ?_⟩
  have he : sqrt u * trial u v η = sqrt v := by
    simp only [trial, ite_eq_right hu₀, ite_eq_right hv₀]
    field_simp [hsu.ne']
  rw [(reciprocal_eq hu hv ht).2 he]
  linarith only [mul_nonneg hη.le (add_nonneg hu hv)]

private lemma root_mem {ι : Type*} (r : PMF ι) (i : ι) :
    i ∈ r.support ↔ sqrt ((r i).toReal) ≠ 0 := by
  rw [r.mem_support_iff]
  constructor
  · intro hi
    exact (Real.sqrt_pos.mpr (ENNReal.toReal_pos hi (r.apply_ne_top i))).ne'
  · intro hn hz
    apply hn
    simp [hz]

private lemma sum_real_masses {ι : Type*} [Fintype ι] (r : PMF ι) :
    ∑ i, (r i).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => r.apply_ne_top i)]
  have he : ∑ i, r i = 1 := by simpa only [tsum_fintype] using r.tsum_coe
  rw [he, ENNReal.toReal_one]

/-- **Reciprocal tests for Hellinger affinity.**
Let `p` and `q` be probability mass functions on a finite alphabet. For a test `h` assigning
each symbol a strictly positive real value, its cost is the expectation of `h` under `p` plus
the expectation of `1/h` under `q`. The greatest lower bound of these costs over all such tests
is twice the Bhattacharyya coefficient of `p` and `q`. This bound is the cost of some such test
if and only if `p` and `q` have the same support.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§7.13, Example 7.3, p. 149, display after (7.88), for the variational formula
in squared-Hellinger notation. The finite-support attainment criterion is
proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hellinger_reciprocal_test_infimum {ι : Type*} [Fintype ι] (p q : PMF ι) :
    let P := fun i => (p i).toReal
    let Q := fun i => (q i).toReal
    let B := 2 * bhattacharyyaCoeff P Q
    let V := {z : ℝ | ∃ h : ι → ℝ, (∀ i, 0 < h i) ∧
      (∑ i, (P i*h i + Q i/h i)) = z}
    IsGLB V B ∧ (B ∈ V ↔ p.support = q.support) := by
  classical
  let P := fun i => (p i).toReal
  let Q := fun i => (q i).toReal
  let B := 2 * bhattacharyyaCoeff P Q
  let C := fun h : ι → ℝ => ∑ i, (P i*h i + Q i/h i)
  let V := {z : ℝ | ∃ h : ι → ℝ, (∀ i, 0 < h i) ∧ C h = z}
  change IsGLB V B ∧ (B ∈ V ↔ p.support = q.support)
  have hp (i : ι) : 0 ≤ P i := ENNReal.toReal_nonneg
  have hq (i : ι) : 0 ≤ Q i := ENNReal.toReal_nonneg
  have hP : ∑ i, P i = 1 := sum_real_masses p
  have hQ : ∑ i, Q i = 1 := sum_real_masses q
  have hb : (∑ i, 2*sqrt (P i*Q i)) = B := by
    dsimp only [B, bhattacharyyaCoeff]
    rw [Finset.mul_sum]
  have lower (h : ι → ℝ) (hh : ∀ i, 0 < h i) : B ≤ C h := by
    rw [← hb]
    exact Finset.sum_le_sum fun i _ => reciprocal_le (hp i) (hq i) (hh i)
  have equal_cost (h : ι → ℝ) (hh : ∀ i, 0 < h i) :
      C h = B ↔ ∀ i, sqrt (P i)*h i = sqrt (Q i) := by
    constructor
    · intro he i
      have hz : (∑ j, ((P j*h j + Q j/h j) - 2*sqrt (P j*Q j))) = 0 := by
        rw [Finset.sum_sub_distrib, hb]
        exact sub_eq_zero.mpr he
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        sub_nonneg.mpr (reciprocal_le (hp j) (hq j) (hh j)))).mp hz i (Finset.mem_univ i)
      exact (reciprocal_eq (hp i) (hq i) (hh i)).1 (sub_eq_zero.mp hi)
    · intro he
      rw [← hb]
      exact Finset.sum_congr rfl fun i _ => (reciprocal_eq (hp i) (hq i) (hh i)).2 (he i)
  constructor
  · constructor
    · rintro _ ⟨h, hh, rfl⟩
      exact lower h hh
    · intro l hl
      by_contra! hbad
      let η := (l-B)/4
      have hη : 0 < η := by dsimp only [η]; linarith
      let h := fun i => trial (P i) (Q i) η
      have hh (i : ι) : 0 < h i := (trial_bound (hp i) (hq i) hη).1
      have hlow : l ≤ C h := hl ⟨h, hh, rfl⟩
      have hhigh : C h ≤ B + 2*η := by
        calc
          _ ≤ ∑ i, (2*sqrt (P i*Q i) + η*(P i+Q i)) :=
            Finset.sum_le_sum fun i _ => (trial_bound (hp i) (hq i) hη).2
          _ = _ := by
            rw [Finset.sum_add_distrib, hb, ← Finset.mul_sum,
              Finset.sum_add_distrib, hP, hQ]
            ring
      dsimp only [η] at hhigh
      linarith only [hbad, hlow, hhigh]
  · constructor
    · rintro ⟨h, hh, hc⟩
      have hm := (equal_cost h hh).1 hc
      ext i
      rw [root_mem p i, root_mem q i]
      change sqrt (P i) ≠ 0 ↔ sqrt (Q i) ≠ 0
      rw [← hm i]
      exact ⟨fun hi => mul_ne_zero hi (hh i).ne',
        fun hprod hi => hprod (by rw [hi, zero_mul])⟩
    · intro hs
      have he (i : ι) : sqrt (P i) ≠ 0 ↔ sqrt (Q i) ≠ 0 := by
        calc
          _ ↔ i ∈ p.support := (root_mem p i).symm
          _ ↔ i ∈ q.support := by rw [hs]
          _ ↔ _ := root_mem q i
      have hz (i : ι) : sqrt (P i) = 0 ↔ sqrt (Q i) = 0 := by
        simpa only [not_not] using not_congr (he i)
      let h := fun i => if sqrt (P i) = 0 then 1 else sqrt (Q i)/sqrt (P i)
      have hh (i : ι) : 0 < h i := by
        by_cases hi : sqrt (P i) = 0
        · simp [h, hi]
        · have hpi := lt_of_le_of_ne (Real.sqrt_nonneg (P i)) (Ne.symm hi)
          have hqi := lt_of_le_of_ne (Real.sqrt_nonneg (Q i)) (Ne.symm ((he i).mp hi))
          simpa [h, hi] using div_pos hqi hpi
      refine ⟨h, hh, (equal_cost h hh).2 ?_⟩
      intro i
      by_cases hi : sqrt (P i) = 0
      · simp [h, hi, (hz i).1 hi]
      · simp only [h, ite_eq_right hi]
        field_simp [hi]

end
end InformationTheory
