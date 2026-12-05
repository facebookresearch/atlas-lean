/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FractionalLinearComparison
public import MathlibExt.Probability.BranchingProcess.Binary

@[expose] public section

open MeasureTheory Set MathlibExt.Probability MathlibExt.Probability.GaltonWatson
  ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.FractionalLinearBounds

/-! ### Fractional-linear functions -/

/-- `φ_FL(0; π, ρ) = ρ` and `φ_FL(1; π, ρ) = 1`. -/
example : fracLinear (1 / 2) (2 / 5) 0 = 2 / 5 ∧ fracLinear (1 / 2) (2 / 5) 1 = 1 := by
  norm_num [fracLinear]

/-- The linear-fractional law with `P(0) = 2 / 5` and `P(k) = (3 / 5) (1 / 2) ^ k` for `k ≥ 1`
has generating function `fracLinear (1 / 2) (2 / 5)`; at `1 / 2` it is `3 / 5`. -/
example : pgf id (linearFractional (1 / 2) (3 / 5)).toMeasure (1 / 2) = 3 / 5 := by
  have h := pgf_linearFractional (π := 1 / 2) (ρ := 2 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num [fracLinear] at h
  norm_num
  exact h

/-- With fixed point `1 / 2` and slope `1 / 2`, `π = 2 / 3` and `ρ = 1 / 3`, so
`φ_FL x = 1 / (3 - 2 x)`. -/
example : fracLinearMatch (1 / 2) (1 / 2) 0 = 1 / 3 ∧ fracLinearMatch (1 / 2) (1 / 2) 1 = 1 := by
  norm_num [fracLinearMatch, fracLinear]

example : fracLinearMatch (1 / 2) (1 / 2) (1 / 2) = 1 / 2 :=
  fracLinearMatch_self (by norm_num) (by norm_num)

example : HasDerivAt (fracLinearMatch (1 / 2) (1 / 2)) (1 / 2) (1 / 2) :=
  hasDerivAt_fracLinearMatch_self (by norm_num) (by norm_num)

/-- `fracLinearMatch (1 / 2) (1 / 2)` is the generating function of the linear-fractional law
`linearFractional (1 - π) (1 - π / 2)` with `π = 2 / 3`; at `0` it is the mass `1 / 3` at `0`. -/
example : pgf id (linearFractional (1 - (1 - 1 / 2) / (1 - 1 / 2 * (1 / 2)))
    (1 - 1 / 2 * ((1 - 1 / 2) / (1 - 1 / 2 * (1 / 2))))).toMeasure 0 = 1 / 3 := by
  rw [pgf_fracLinearMatch (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨le_rfl, zero_le_one⟩]
  norm_num [fracLinearMatch, fracLinear]

/-- `φ_FL^[2] 0 = q (1 - γ²) / (1 - γ² q) = 3 / 7` for `q = γ = 1 / 2`; directly,
`φ_FL (φ_FL 0) = φ_FL (1 / 3) = 1 / (3 - 2 / 3) = 3 / 7`. -/
example : (fracLinearMatch (1 / 2) (1 / 2))^[2] 0 = 3 / 7 := by
  rw [iterate_fracLinearMatch_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : (fracLinearMatch (1 / 2) (1 / 2))^[2] 0 = 3 / 7 := by
  norm_num [fracLinearMatch, fracLinear]

/-- Uniqueness: the fractional-linear function `1 / (3 - 2 x)` has value and slope `1 / 2` at
`1 / 2`, so its parameters are those of `fracLinearMatch (1 / 2) (1 / 2)`. -/
example (π ρ : ℝ) (hfix : fracLinear π ρ (1 / 2) = 1 / 2)
    (hder : HasDerivAt (fracLinear π ρ) (1 / 2) (1 / 2)) : π = 2 / 3 ∧ ρ = 1 / 3 := by
  obtain ⟨h1, h2, -⟩ := eq_fracLinearMatch_of_hasDerivAt (by norm_num) (by norm_num)
    (by norm_num) hfix hder
  norm_num at h1
  exact ⟨h1, by rw [h2, h1]; norm_num⟩

/-! ### The slope at the extinction probability: binary offspring -/

/-- For the binary law with `P(0) = 1 / 4` and `P(2) = 3 / 4`, `q = 1 / 3` and the slope there is
`γ = 2 p q = 1 / 2`. -/
example : extinctionProb (binaryOffspring (3 / 4)) = 1 / 3 := by
  rw [extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : extinctionRate (binaryOffspring (3 / 4)) = 1 / 2 := by
  have hq : extinctionProb (binaryOffspring (3 / 4)) = 1 / 3 := by
    rw [extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hpgf : pgf id (binaryOffspring (3 / 4)) = fun s => 1 - 3 / 4 + 3 / 4 * s ^ 2 :=
    funext (pgf_binaryOffspring (by norm_num) (by norm_num))
  have hd : HasDerivAt (fun s : ℝ => 1 - 3 / 4 + 3 / 4 * s ^ 2) (3 / 4 * (2 * (1 / 3)))
      (1 / 3) := by
    simpa using ((hasDerivAt_pow 2 (1 / 3 : ℝ)).const_mul (3 / 4 : ℝ)).const_add (1 - 3 / 4)
  rw [extinctionRate, hq, hpgf, hd.deriv]
  norm_num

/-- `extinctionRate_mem_Ioo` and `tendsto_extinctionRate` apply to the binary law. -/
example : extinctionRate (binaryOffspring (3 / 4)) ∈ Ioo 0 1 := by
  have : IsProbabilityMeasure (binaryOffspring (3 / 4)) :=
    binaryOffspring_isProbabilityMeasure (by norm_num) (by norm_num)
  have hq : extinctionProb (binaryOffspring (3 / 4)) = 1 / 3 := by
    rw [extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact extinctionRate_mem_Ioo (by rw [hq]; norm_num) (by rw [hq]; norm_num)

example (n : ℕ) : (law (binaryOffspring (3 / 4)) n).real {0} < 1 / 3 := by
  have : IsProbabilityMeasure (binaryOffspring (3 / 4)) :=
    binaryOffspring_isProbabilityMeasure (by norm_num) (by norm_num)
  have hq : extinctionProb (binaryOffspring (3 / 4)) = 1 / 3 := by
    rw [extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h := (tendsto_extinctionRate (ν := binaryOffspring (3 / 4)) (by rw [hq]; norm_num)
    (by rw [hq]; norm_num)).1 n
  rwa [hq] at h

/-! ### Poisson, binomial and negative-binomial offspring

These instances satisfy the hypothesis of `law_real_zero_mem_Icc_of_fracLinearMatch_le`, so its
bounds are not vacuous. -/

example (n : ℕ) : (law (poissonMeasure 2) n).real {0} ≤ extinctionProb (poissonMeasure 2) :=
  (law_real_zero_mem_Icc_poissonMeasure (by norm_num) n).1.2

example (n : ℕ) : extinctionProb (poissonMeasure 2) * (1 - extinctionRate (poissonMeasure 2) ^ n) /
    (1 - extinctionRate (poissonMeasure 2) ^ n * extinctionProb (poissonMeasure 2)) ≤
      (law (poissonMeasure 2) n).real {0} :=
  (law_real_zero_mem_Icc_poissonMeasure (by norm_num) n).1.1

/-- At `x = 0` the Poisson comparison is strict: `φ_FL 0 < e^{-m}` (Bürger's remark after the
proof of Theorem 4.1), since `0` is neither `q` nor `1`. -/
example :
    fracLinearMatch (extinctionProb (poissonMeasure 2)) (extinctionRate (poissonMeasure 2)) 0 <
      pgf id (poissonMeasure 2) 0 := by
  obtain ⟨hle, heq⟩ := fracLinearMatch_le_pgf_poissonMeasure (m := 2) (by norm_num)
    (x := 0) ⟨le_rfl, zero_le_one⟩
  refine lt_of_le_of_ne hle fun h => ?_
  rcases heq.1 h with h0 | h0
  · have hq := (law_real_zero_mem_Icc_poissonMeasure (m := 2) (by norm_num) 1).1.1
    -- `q = 0` would force `P⁽¹⁾ = e^{-2} ≤ 0`
    have hpos : 0 < extinctionProb (poissonMeasure 2) := by
      have h1 := (law_real_zero_mem_Icc_poissonMeasure (m := 2) (by norm_num) 1).1.2
      rw [law_real_zero, Function.iterate_one] at h1
      refine lt_of_lt_of_le ?_ h1
      rw [pgf_zero id _ measurable_id]
      simp only [id_eq, Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton]
      positivity
    linarith
  · norm_num at h0

/-- `Bin(3, 1 / 2)`: `k p = 3 / 2 > 1`. -/
example : ∀ x ∈ Icc (0 : ℝ) 1,
    fracLinearMatch (extinctionProb (binomial 3 ⟨1 / 2, by norm_num, by norm_num⟩))
        (extinctionRate (binomial 3 ⟨1 / 2, by norm_num, by norm_num⟩)) x ≤
      pgf id (binomial 3 ⟨1 / 2, by norm_num, by norm_num⟩) x := fun x hx =>
  ((fracLinearMatch_le_pgf_binomial (k := 3) (by norm_num) (p := ⟨1 / 2, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num)).2 x hx).1

/-- The extinction probability of `Bin(2, 3 / 4)` is `ξ ^ 2` with `ξ = 1 / 3`: the parametrization
`p = (1 - ξ) / (1 - ξ ^ 2) = 1 / (1 + ξ)` gives `ξ = 1 / 3`. -/
example : extinctionProb (binomial 2 ⟨3 / 4, by norm_num, by norm_num⟩) = 1 / 9 := by
  obtain ⟨ξ, hξ, hq, hp⟩ := (fracLinearMatch_le_pgf_binomial (k := 2) le_rfl
    (p := ⟨3 / 4, by norm_num, by norm_num⟩) (by norm_num) (by norm_num)).1
  have hξ' : ξ = 1 / 3 := by
    have h1 : 1 - ξ ^ 2 ≠ 0 := by nlinarith [hξ.1, hξ.2]
    simp only at hp
    rw [eq_div_iff h1] at hp
    nlinarith [hξ.1, hξ.2]
  rw [hq, hξ']
  norm_num

example (n : ℕ) :
    1 - (law (binomial 2 ⟨3 / 4, by norm_num, by norm_num⟩) n).real {0} ≥
      1 - extinctionProb (binomial 2 ⟨3 / 4, by norm_num, by norm_num⟩) :=
  (law_real_zero_mem_Icc_binomial (k := 2) le_rfl (by norm_num) (by norm_num) n).2.1

/-- The negative binomial law with size `2` and mean `2` (`p = 1 / 2`). -/
example : ∀ x ∈ Icc 0 (extinctionProb (negBinomialMeasure 2 2)),
    fracLinearMatch (extinctionProb (negBinomialMeasure 2 2))
        (extinctionRate (negBinomialMeasure 2 2)) x ≤ pgf id (negBinomialMeasure 2 2) x :=
  fun x hx => by
    have := ((fracLinearMatch_le_pgf_negBinomialMeasure (r := 2) le_rfl (μ := 2)
      (by norm_num)).2 x (by exact_mod_cast hx)).1
    exact_mod_cast this

/-- For size `2` and mean `2`, `p = 1 / 2`, and the parametrization gives `ζ = (√5 - 1) / 2`:
`ζ (1 + ζ) = 1`, i.e. `q = ζ ^ 2 = 1 - ζ = (3 - √5) / 2`. -/
example : ∃ ζ ∈ Ioo (0 : ℝ) 1, extinctionProb (negBinomialMeasure 2 2) = ζ ^ 2 ∧
    ζ * (1 + ζ) = 1 := by
  obtain ⟨ζ, hζ, hq, hp⟩ := (fracLinearMatch_le_pgf_negBinomialMeasure (r := 2) le_rfl (μ := 2)
    (by norm_num)).1
  refine ⟨ζ, hζ, by exact_mod_cast hq, ?_⟩
  have h3 : ζ ^ 3 < 1 := pow_lt_one₀ (n := 3) hζ.1.le hζ.2 (by norm_num)
  have h1 : 1 - ζ ^ 3 ≠ 0 := by linarith
  norm_num at hp
  rw [eq_div_iff h1] at hp
  -- `(1 - ζ ^ 3) / 2 = ζ (1 - ζ ^ 2)`, i.e. `(1 - ζ) (1 + ζ + ζ ^ 2 - 2 ζ (1 + ζ)) = 0`
  have h2 : (1 - ζ) * (1 - ζ - ζ ^ 2) = 0 := by linear_combination (2 : ℝ) * hp
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (by linarith [hζ.2])
  · linarith

/-! ### At most three offspring -/

/-- The masses `a, b, c, d` at `0, 1, 2, 3`. -/
noncomputable def mass4 (a b c d : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ + 4 => 0

/-- The law on `{0, 1, 2, 3}` with masses `a, b, c, d`. -/
noncomputable def law4 (a b c d : ℝ) : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal (mass4 a b c d k) • Measure.dirac k

lemma mass4_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (k : ℕ) :
    0 ≤ mass4 a b c d k := by
  rcases k with _ | _ | _ | _ | k <;> simp [mass4, *]

lemma isProbabilityMeasure_law4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a + b + c + d = 1) : IsProbabilityMeasure (law4 a b c d) := by
  refine HasSum.isProbabilityMeasure_sum_dirac (mass4_nonneg ha hb hc hd) ?_
  have : HasSum (mass4 a b c d) (∑ k ∈ Finset.range 4, mass4 a b c d k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]
    rfl
  simpa [Finset.sum_range_succ, mass4, h] using this

lemma law4_singleton (a b c d : ℝ) (k : ℕ) :
    law4 a b c d {k} = ENNReal.ofReal (mass4 a b c d k) :=
  Measure.sum_smul_dirac_singleton

lemma law4_real {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (k : ℕ) :
    (law4 a b c d).real {k} = mass4 a b c d k := by
  rw [measureReal_def, law4_singleton, ENNReal.toReal_ofReal (mass4_nonneg ha hb hc hd k)]

lemma law4_four_le (a b c d : ℝ) (k : ℕ) (hk : 4 ≤ k) : law4 a b c d {k} = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [law4_singleton, add_comm]
  simp [mass4]

/-- `p₀⁽ʳ⁾ = -1` for `p₂ = 5 / 8` and `p₃ = 1 / 8`: there `8 p₃ + (p₂ + p₃)² = (5 / 4)²`. -/
example : fracLinearThreshold (5 / 8) (1 / 8) = -1 := by
  rw [fracLinearThreshold, show (8 * (1 / 8) + (5 / 8 + 1 / 8) ^ 2 : ℝ) = (5 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- **The bound fails.** For `(p₀, p₁, p₂, p₃) = (1 / 10, 7 / 10, 0, 1 / 5)` (mean `13 / 10`),
`p₀⁽ʳ⁾ > 3 / 10 > p₀`, so the fractional-linear lower bound fails for some `n`. -/
example :
    ¬ ∀ n : ℕ, extinctionProb (law4 (1 / 10) (7 / 10) 0 (1 / 5)) *
        (1 - extinctionRate (law4 (1 / 10) (7 / 10) 0 (1 / 5)) ^ n) /
        (1 - extinctionRate (law4 (1 / 10) (7 / 10) 0 (1 / 5)) ^ n *
          extinctionProb (law4 (1 / 10) (7 / 10) 0 (1 / 5))) ≤
      (law (law4 (1 / 10) (7 / 10) 0 (1 / 5)) n).real {0} := by
  have : IsProbabilityMeasure (law4 (1 / 10) (7 / 10) 0 (1 / 5)) :=
    isProbabilityMeasure_law4 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hr := fun k => law4_real (a := 1 / 10) (b := 7 / 10) (c := 0) (d := 1 / 5) (by norm_num)
    (by norm_num) le_rfl (by norm_num) k
  rw [(fracLinearMatch_le_iff_of_support_subset (law4_four_le _ _ _ _)
    (by rw [hr]; norm_num [mass4]) (by rw [hr]; norm_num [mass4])
    (by rw [hr, hr, hr]; norm_num [mass4])).1, hr, hr, hr]
  simp only [mass4, not_le, fracLinearThreshold]
  have hs : Real.sqrt (8 * (1 / 5) + (0 + 1 / 5) ^ 2) < 7 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith

/-- **The comparison fails.** For the same law, `φ_FL ≤ φ` fails somewhere on `[0, q]`. -/
example :
    ¬ ∀ x ∈ Icc 0 (extinctionProb (law4 (1 / 10) (7 / 10) 0 (1 / 5))),
      fracLinearMatch (extinctionProb (law4 (1 / 10) (7 / 10) 0 (1 / 5)))
          (extinctionRate (law4 (1 / 10) (7 / 10) 0 (1 / 5))) x ≤
        pgf id (law4 (1 / 10) (7 / 10) 0 (1 / 5)) x := by
  have : IsProbabilityMeasure (law4 (1 / 10) (7 / 10) 0 (1 / 5)) :=
    isProbabilityMeasure_law4 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hr := fun k => law4_real (a := 1 / 10) (b := 7 / 10) (c := 0) (d := 1 / 5) (by norm_num)
    (by norm_num) le_rfl (by norm_num) k
  rw [(fracLinearMatch_le_iff_of_support_subset (law4_four_le _ _ _ _)
    (by rw [hr]; norm_num [mass4]) (by rw [hr]; norm_num [mass4])
    (by rw [hr, hr, hr]; norm_num [mass4])).2.1, hr, hr, hr]
  simp only [mass4, not_le, fracLinearThreshold]
  have hs : Real.sqrt (8 * (1 / 5) + (0 + 1 / 5) ^ 2) < 7 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith

/-- **The bound holds although `p₁ = 0`.** For `(p₀, p₁, p₂, p₃) = (2 / 5, 0, 3 / 10, 3 / 10)`
(mean `3 / 2`), `p₀⁽ʳ⁾ ≤ 7 / 20 < p₀`: the lower bound holds for every `n`, although Bürger's
condition (4.53) also asks for `p₀ < 1 - p₂ - p₃`, that is `p₁ > 0`. -/
example (n : ℕ) :
    extinctionProb (law4 (2 / 5) 0 (3 / 10) (3 / 10)) *
        (1 - extinctionRate (law4 (2 / 5) 0 (3 / 10) (3 / 10)) ^ n) /
        (1 - extinctionRate (law4 (2 / 5) 0 (3 / 10) (3 / 10)) ^ n *
          extinctionProb (law4 (2 / 5) 0 (3 / 10) (3 / 10))) ≤
      (law (law4 (2 / 5) 0 (3 / 10) (3 / 10)) n).real {0} := by
  have : IsProbabilityMeasure (law4 (2 / 5) 0 (3 / 10) (3 / 10)) :=
    isProbabilityMeasure_law4 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hr := fun k => law4_real (a := 2 / 5) (b := 0) (c := 3 / 10) (d := 3 / 10) (by norm_num)
    le_rfl (by norm_num) (by norm_num) k
  refine (fracLinearMatch_le_iff_of_support_subset (law4_four_le _ _ _ _)
    (by rw [hr]; norm_num [mass4]) (by rw [hr]; norm_num [mass4])
    (by rw [hr, hr, hr]; norm_num [mass4])).1.2 ?_ n
  rw [hr, hr, hr]
  simp only [mass4, fracLinearThreshold]
  have hs : 0 ≤ Real.sqrt (8 * (3 / 10) + (3 / 10 + 3 / 10) ^ 2) := Real.sqrt_nonneg _
  nlinarith

/-- For `(p₀, p₁, p₂, p₃) = (1 / 4, 1 / 4, 1 / 4, 1 / 4)` (mean `3 / 2`), the comparison holds on
all of `[0, 1]`. -/
example : ∀ x ∈ Icc (0 : ℝ) 1,
    fracLinearMatch (extinctionProb (law4 (1 / 4) (1 / 4) (1 / 4) (1 / 4)))
        (extinctionRate (law4 (1 / 4) (1 / 4) (1 / 4) (1 / 4))) x ≤
      pgf id (law4 (1 / 4) (1 / 4) (1 / 4) (1 / 4)) x := by
  have : IsProbabilityMeasure (law4 (1 / 4) (1 / 4) (1 / 4) (1 / 4)) :=
    isProbabilityMeasure_law4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hr := fun k => law4_real (a := 1 / 4) (b := 1 / 4) (c := 1 / 4) (d := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) k
  refine (fracLinearMatch_le_iff_of_support_subset (law4_four_le _ _ _ _)
    (by rw [hr]; norm_num [mass4]) (by rw [hr]; norm_num [mass4])
    (by rw [hr, hr, hr]; norm_num [mass4])).2.2.2 ?_
  rw [hr, hr, hr]
  simp only [mass4, fracLinearThreshold]
  rw [show (8 * (1 / 4) + (1 / 4 + 1 / 4) ^ 2 : ℝ) = (3 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end MathlibExtTest.Probability.BranchingProcess.FractionalLinearBounds
