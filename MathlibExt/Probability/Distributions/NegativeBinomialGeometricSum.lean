/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Card

/-!
# Negative binomial laws as sums of geometric counts

The number of failures before the first success in independent trials with success probability
`p` is geometric, with mass `(1 - p) ^ d * p` at `d`. Adding `N` independent such counts gives the
number of failures before the `N`-th success, with the negative binomial mass
`C(n + N - 1, n) p ^ N (1 - p) ^ n` at `n`. This file states these facts for the real-shape mass
`negBinomialPMF` of `NegativeBinomialSplitting` at a natural shape `N`, as an identity of mass
functions, for a product of Mathlib's `geometricMeasure`, and for independent geometric counts
on any probability space.

## Main results

* `ProbabilityTheory.negBinomialPMF_natCast_eq_choose`: at a natural shape `N`,
  `negBinomialPMF N p n = C(n + N - 1, n) p ^ N (1 - p) ^ n` for every real `p`.
* `ProbabilityTheory.negBinomialPMF_natCast_zero`, `ProbabilityTheory.negBinomialPMF_zero_left`,
  `ProbabilityTheory.negBinomialPMF_one_left`: the mass `p ^ N` at `0`, the point mass at `0` for
  shape `0`, and the geometric mass for shape `1`.
* `ProbabilityTheory.sum_antidiagonalTuple_prod_geometric`: summing `∏ i, (1 - p) ^ d i * p` over
  the tuples `d : Fin N → ℕ` with `∑ i, d i = n` gives `negBinomialPMF N p n`.
* `ProbabilityTheory.measureReal_pi_geometricMeasure_sum`: under the product of `N` copies of
  `geometricMeasure p` with `p ≠ 0`, the coordinate sum takes the value `n` with probability
  `negBinomialPMF N p n`.
* `ProbabilityTheory.measureReal_sum_eq_negBinomialPMF`: for independent counts `G i` with
  `P(G i = d) = (1 - p) ^ d * p`, `P(∑ i < N, G i = n) = negBinomialPMF N p n`.

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250.
-/

open MeasureTheory Finset

namespace ProbabilityTheory

public section

/-- **Negative binomial mass at a natural shape.** For natural numbers `N` and `n` and every real
`p`, `negBinomialPMF N p n = C(n + N - 1, n) p ^ N (1 - p) ^ n`, with natural subtraction (so the
case `N = 0` gives `1` at `n = 0` and `0` at `n ≥ 1`).

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250. -/
theorem negBinomialPMF_natCast_eq_choose (N n : ℕ) (p : ℝ) :
    negBinomialPMF N p n = ((n + N - 1).choose n : ℝ) * p ^ N * (1 - p) ^ n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [negBinomialPMF]
    · have h : (n - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [negBinomialPMF, h, hn.ne']
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [← negBinomialTrialsPMF_add_eq_negBinomialPMF hN, negBinomialTrialsPMF]
    have h1 : M + 1 + n - 1 = M + n := by omega
    have h2 : M + 1 + n - (M + 1) = n := by omega
    have h3 : n + (M + 1) - 1 = M + n := by omega
    simp only [Nat.le_add_right, ↓reduceIte, h1, h2, h3, Nat.add_sub_cancel]
    rw [Nat.choose_symm_add]

/-- **Mass of no failures.** For natural numbers `N` and every real `p`,
`negBinomialPMF N p 0 = p ^ N`.

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250. -/
theorem negBinomialPMF_natCast_zero (N : ℕ) (p : ℝ) : negBinomialPMF N p 0 = p ^ N := by
  simp [negBinomialPMF_natCast_eq_choose]

/-- **Shape zero is the point mass at zero.** For every real `p` and natural `n`,
`negBinomialPMF 0 p n = if n = 0 then 1 else 0`.

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250. -/
theorem negBinomialPMF_zero_left (p : ℝ) (n : ℕ) :
    negBinomialPMF 0 p n = if n = 0 then 1 else 0 := by
  have h := negBinomialPMF_natCast_eq_choose 0 n p
  rw [Nat.cast_zero] at h
  rw [h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h0 : (n - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0, hn.ne']

/-- **Shape one is geometric.** For every real `p` and natural `n`,
`negBinomialPMF 1 p n = (1 - p) ^ n * p`, the mass of `n` failures before the first success.

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250. -/
theorem negBinomialPMF_one_left (p : ℝ) (n : ℕ) : negBinomialPMF 1 p n = (1 - p) ^ n * p := by
  have h := negBinomialPMF_natCast_eq_choose 1 n p
  rw [Nat.cast_one] at h
  rw [h, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul, pow_one, mul_comm]

/-- Stars and bars: there are `C(n + N - 1, n)` tuples `d : Fin N → ℕ` with `∑ i, d i = n`.
PhyslibExt's `Chemistry.FiniteEnsembles.card_antidiagonalTuple` states the same count, but
MathlibExt does not import PhyslibExt. -/
private theorem card_antidiagonalTuple (N n : ℕ) :
    (Finset.Nat.antidiagonalTuple N n).card = (n + N - 1).choose n := by
  classical
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple, ← Finset.map_sym_eq_piAntidiag,
    Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin, Nat.add_comm N n]

/-- **Convolution of `N` geometric mass functions.** For natural numbers `N` and `n` and every
real `p`, the sum of `∏ i, (1 - p) ^ d i * p` over the tuples `d : Fin N → ℕ` with
`∑ i, d i = n` equals `negBinomialPMF N p n`.

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250. -/
theorem sum_antidiagonalTuple_prod_geometric (N n : ℕ) (p : ℝ) :
    ∑ d ∈ Finset.Nat.antidiagonalTuple N n, ∏ i, (1 - p) ^ d i * p = negBinomialPMF N p n := by
  have hconst : ∀ d ∈ Finset.Nat.antidiagonalTuple N n,
      ∏ i, (1 - p) ^ d i * p = (1 - p) ^ n * p ^ N := by
    intro d hd
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.Nat.mem_antidiagonalTuple.mp hd, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_antidiagonalTuple, nsmul_eq_mul,
    negBinomialPMF_natCast_eq_choose]
  ring

/-- **Sum of `N` independent geometric coordinates.** For `p` in the unit interval with `p ≠ 0`
and natural numbers `N` and `n`, under the product `Measure.pi` of `N` copies of
`geometricMeasure p` on `Fin N → ℕ`, the coordinate sum equals `n` with probability
`negBinomialPMF N p n`.

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250. -/
theorem measureReal_pi_geometricMeasure_sum {p : unitInterval} (hp : p ≠ 0) (N n : ℕ) :
    (Measure.pi fun _ : Fin N => geometricMeasure p).real {y | ∑ i, y i = n} =
      negBinomialPMF N p n := by
  have hset : {y : Fin N → ℕ | ∑ i, y i = n} = ↑(Finset.Nat.antidiagonalTuple N n) := by
    ext y
    simp [Finset.Nat.mem_antidiagonalTuple]
  rw [hset, ← sum_measureReal_singleton, ← sum_antidiagonalTuple_prod_geometric]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hpi : ({d} : Set (Fin N → ℕ)) = Set.univ.pi fun i => {d i} := by
    ext y
    simp [funext_iff]
  rw [hpi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def, geometricMeasure_real_singleton hp]

/-- **Independent geometric counts sum to a negative binomial count.** Let `μ` be a probability
measure and `G : ℕ → Ω → ℕ` measurable, mutually independent counts with
`μ.real (G i ⁻¹' {d}) = (1 - p) ^ d * p` for every `i` and `d`, for a real `p`. Then for natural
numbers `N` and `n`, `μ.real {ω | ∑ i ∈ range N, G i ω = n} = negBinomialPMF N p n`.

Source: N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250. -/
theorem measureReal_sum_eq_negBinomialPMF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (G i))
    (hind : iIndepFun G μ) {p : ℝ} (hlaw : ∀ i d, μ.real (G i ⁻¹' {d}) = (1 - p) ^ d * p)
    (N n : ℕ) : μ.real {ω | ∑ i ∈ range N, G i ω = n} = negBinomialPMF N p n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, negBinomialPMF_zero_left]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hset : {ω : Ω | ∑ i ∈ range 0, G i ω = n} = ∅ := by
        ext ω
        simp [hn.ne]
      rw [hset]
      simp [hn.ne']
  · set H : ℕ → Ω → ℕ := fun i ω => G i ω + 1 with hH
    have hHm : ∀ i, Measurable (H i) := fun i => (hmeas i).add_const 1
    have hHind : iIndepFun H μ :=
      hind.comp (fun _ x => x + 1) fun _ => measurable_id.add_const 1
    have hHlaw : ∀ i d, μ.real (H i ⁻¹' {d}) = geometricTrialsPMF p d := by
      intro i d
      cases d with
      | zero =>
        have hempty : H i ⁻¹' {0} = ∅ := by
          ext ω
          simp [hH]
        simp [hempty, geometricTrialsPMF]
      | succ d =>
        have hpre : H i ⁻¹' {d + 1} = G i ⁻¹' {d} := by
          ext ω
          simp [hH]
        rw [hpre, hlaw, geometricTrialsPMF, mul_comm]
    have hset : {ω | ∑ i ∈ range N, G i ω = n} = {ω | ∑ i ∈ range N, H i ω = N + n} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hH, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, smul_eq_mul, mul_one]
      omega
    rw [hset, measureReal_sum_eq_negBinomialTrialsPMF hHm hHind hHlaw hN,
      negBinomialTrialsPMF_add_eq_negBinomialPMF hN]

end

end ProbabilityTheory
