/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PartialBellPolynomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import MathlibExt.Probability.Statistics.Sufficiency.Discrete
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FieldSimp

/-!
# Occupancy sampling from Gibbs–Poisson abundance models

A population has `n` species whose abundances `ξ_1, …, ξ_n` are independent, each with the
Gibbs–Poisson (compound Poisson) law `P(ξ = k) ∝ σ_k(θ) x^k / k!`, where
`e^{θ φ(x)} = ∑_k σ_k(θ) x^k / k!` for the weight function `φ(x) = ∑_{m ≥ 1} φ_m x^m / m!`.
A `k`-sample is the abundance vector conditioned on summing to `k` (Kolchin's generalized
allocation scheme), and `P_{n,k}` is the number of distinct species in it.

## Main definitions

* `sigma`: the polynomials `σ_k(θ) = ∑_l B_{k,l}(φ•) θ^l`, through
  `MetaMathlibExt.partialBellPolynomial`.
* `gpLaw`: the Gibbs–Poisson abundance law.
* `sampleLaw`: the law of the `k`-sample, a conditional law of the product of `n` copies of
  `gpLaw`.
* `occupiedCount`: the number of occupied boxes of an occupancy vector.
* `occupiedLaw`: the law of the occupancies of the occupied boxes, in box order.

## Main results

* `occupancy_law_and_sufficiency`: the partition function, the independence of the sample's law
  from `x`, the sufficiency of `P_{n,k}` for `n`, and the generating function, mass function,
  mean, variance and Bell–Stirling form of the law of `P_{n,k}`.

## Implementation notes

* The formal power series `exp(θ F)`, for `F = ∑_{m ≥ 1} φ_m X^m / m!`, is Mathlib's
  `PowerSeries.exp` rescaled by `θ` and substituted at `F` (`partitionSeries`). It gives the
  binomial convolution `σ_k(a + b) = ∑_j C(k, j) σ_j(a) σ_{k-j}(b)` (`sigma_add`) and
  `exp(θ F)^n = exp(nθ F)` (`partitionSeries_pow`). The identity
  `B_{k,l}(y) = k!/l! [X^k] (∑_{j ≥ 1} y_j X^j / j!)^l` (`partialBellPolynomial_eq_coeff`)
  adapts the multinomial expansion in
  `MathlibExt.Combinatorics.Enumerative.ColoredCompositionPartialBell`.
* The sample's law at an occupancy vector `v` is the Maxwell–Boltzmann law
  `k!/σ_k(nθ) ∏_i σ_{v_i}(θ)/v_i!` (`sampleLaw_singleton`), Eq. (12) of the source.
* The occupancies of the occupied boxes are listed in increasing box order, one way of labelling
  them. Their law (`occupiedLaw_apply`) is Eq. (15) of the source.
* The generating function and the alternating sum are stated for `k ≥ 1`. For `k = 0` the sample
  is the zero vector, so `P_{n,0} = 0`, while the right side of the generating function is
  `1 - (1 - u)^n`.
* The source's sampling formulae for infinitely many species (its Section 2.6) are not stated.

## References

* T. Huillet and S. Martínez, *Occupancy distributions arising in sampling from Gibbs-Poisson
  abundance models*, J. Stat. Phys. 153 (2013), 763–800, https://doi.org/10.1007/s10955-013-0865-y;
  arXiv:1307.3000v2 (the version read).
-/

open Finset PowerSeries MeasureTheory ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.GibbsPoisson

@[expose] public section

-- The power series `∑_{m ≥ 1} γ_m X^m`.
noncomputable def series (γ : ℕ → ℝ) : ℝ⟦X⟧ :=
  mk fun j => if j = 0 then 0 else γ j

-- The exponential generating function `∑_{m ≥ 1} φ_m X^m / m!` of the weights.
noncomputable def weightSeries (φ : ℕ → ℝ) : ℝ⟦X⟧ :=
  series fun m => φ m / m.factorial

/-- **Bell polynomials of a Gibbs–Poisson partition function.** For a real sequence
$(\phi_m)_{m \ge 1}$, a natural number $k$ and a real number $\theta$,

$$\sigma_k(\theta) = \sum_{l=0}^{k} B_{k,l}(\phi_\bullet)\,\theta^l,$$

where $B_{k,l}(\phi_\bullet)$ is the partial Bell polynomial in $\phi_1, \phi_2, \dots$.

Source: introduced here, for the polynomials $\sigma_k(\theta)$ of T. Huillet and S. Martínez,
*Occupancy distributions arising in sampling from Gibbs-Poisson abundance models*, J. Stat.
Phys. 153 (2013) 763–800, numbering of arXiv:1307.3000v2 (the version read), Section 2.1,
Eq. (5), p. 4, which are stated there for $\phi_m \ge 0$ with $\phi_1 > 0$ and for
$\theta > 0$ (Section 2.1, pp. 3–4). -/
noncomputable def sigma (φ : ℕ → ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  ∑ l ∈ range (k + 1), MetaMathlibExt.partialBellPolynomial k l φ * θ ^ l

section EGF

-- The multiplicity vectors `m` (with `m i` parts of size `i + 1`) of `k` parts summing to `n`,
-- as they index the partial Bell polynomial `B_{n,k}`.
private theorem piAntidiag_filter_eq (n k : ℕ) :
    (univ.piAntidiag k).filter (fun m : Fin (n + 1) → ℕ => n = ∑ i, m i * (i.val + 1)) =
      (Fintype.piFinset fun _ : Fin (n + 1) => range (n + 1)).filter
        (fun m => (∑ i, (i.val + 1) * m i = n) ∧ ∑ i, m i = k) := by
  ext m
  simp only [mem_filter, mem_piAntidiag, Fintype.mem_piFinset, mem_range, mem_univ,
    implies_true, and_true]
  have hcomm : ∑ i, m i * (i.val + 1) = ∑ i, (i.val + 1) * m i :=
    sum_congr rfl fun i _ => Nat.mul_comm _ _
  rw [hcomm]
  constructor
  · rintro ⟨hk, hn⟩
    refine ⟨fun i => ?_, hn.symm, hk⟩
    have hle : (i.val + 1) * m i ≤ ∑ j, (j.val + 1) * m j :=
      single_le_sum (f := fun j : Fin (n + 1) => (j.val + 1) * m j)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have : m i ≤ (i.val + 1) * m i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  · rintro ⟨_, hn, hk⟩
    exact ⟨hk, hn.symm⟩

private theorem coeff_series_pow_eq_sum (γ : ℕ → ℝ) (n k : ℕ) :
    coeff n (series γ ^ k) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin (n + 1) => range (n + 1)).filter
          (fun m => (∑ i, (i.val + 1) * m i = n) ∧ ∑ i, m i = k),
        (Nat.multinomial univ m : ℝ) * ∏ i, γ (i.val + 1) ^ m i := by
  have hA : coeff n (series γ ^ k) =
      coeff n ((∑ i : Fin (n + 1), monomial (i.val + 1) (γ (i.val + 1))) ^ k) := by
    rw [coeff_pow, coeff_pow]
    refine sum_congr rfl fun l hl => prod_congr rfl fun i hi => ?_
    have hle : l i ≤ n := by
      rw [mem_finsuppAntidiag] at hl
      rw [← hl.1]
      exact single_le_sum (fun _ _ => Nat.zero_le _) hi
    rw [series, coeff_mk, map_sum]
    simp_rw [coeff_monomial]
    rw [Fin.sum_univ_eq_sum_range (fun j => if l i = j + 1 then γ (j + 1) else 0) (n + 1)]
    rcases Nat.eq_zero_or_pos (l i) with h0 | hpos
    · rw [h0]
      simp
    · rw [sum_eq_single (l i - 1)]
      · rw [Nat.sub_add_cancel hpos]
        simp [hpos.ne']
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro hmem
        exact absurd (mem_range.mpr (by omega)) hmem
  have hB : coeff n ((∑ i : Fin (n + 1), monomial (i.val + 1) (γ (i.val + 1))) ^ k) =
      ∑ m ∈ (univ : Finset (Fin (n + 1))).piAntidiag k, (Nat.multinomial univ m : ℝ) *
        (if n = ∑ i, m i * (i.val + 1) then ∏ i, γ (i.val + 1) ^ m i else 0) := by
    rw [sum_pow_eq_sum_piAntidiag, map_sum]
    refine sum_congr rfl fun m _ => ?_
    have hp : ∏ i : Fin (n + 1), (monomial (i.val + 1) (γ (i.val + 1))) ^ m i =
        monomial (∑ i, m i * (i.val + 1)) (∏ i : Fin (n + 1), γ (i.val + 1) ^ m i) := by
      simp_rw [monomial_pow]
      rw [prod_monomial]
    rw [hp, ← nsmul_eq_mul, map_nsmul, coeff_monomial, nsmul_eq_mul]
  rw [hA, hB]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter, piAntidiag_filter_eq]

private theorem prod_factorial_dvd {n : ℕ} (m : Fin (n + 1) → ℕ)
    (hm : ∑ i, (i.val + 1) * m i = n) :
    ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i ∣ n.factorial := by
  calc ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i
      ∣ ∏ i, ((i.val + 1) * m i).factorial := prod_dvd_prod_of_dvd _ _ fun i _ =>
        Dvd.intro_left (Nat.uniformBell (m i) (i.val + 1)) (by
          rw [mul_comm (i.val + 1), ← Nat.uniformBell_mul_eq (m i) (Nat.succ_ne_zero i.val)]
          ring)
    _ ∣ (∑ i, (i.val + 1) * m i).factorial := Nat.prod_factorial_dvd_factorial_sum _ _
    _ = n.factorial := by rw [hm]

private theorem partialBell_eq_sum (γ : ℕ → ℝ) (n k : ℕ) :
    (k.factorial : ℝ) / n.factorial *
        MetaMathlibExt.partialBellPolynomial n k (fun j => (j.factorial : ℝ) * γ j) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin (n + 1) => range (n + 1)).filter
          (fun m => (∑ i, (i.val + 1) * m i = n) ∧ ∑ i, m i = k),
        (Nat.multinomial univ m : ℝ) * ∏ i, γ (i.val + 1) ^ m i := by
  rw [MetaMathlibExt.partialBellPolynomial, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hn, hk⟩ := (mem_filter.mp hm).2
  have hdvd := prod_factorial_dvd m hn
  have hD : ((∏ i, (m i).factorial * (i.val + 1).factorial ^ m i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdvd n.factorial_pos).ne'
  have hspec : (∏ i, ((m i).factorial : ℝ)) * Nat.multinomial univ m = k.factorial := by
    rw [← hk]
    exact_mod_cast Nat.multinomial_spec univ m
  have hn' : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Nat.cast_div hdvd hD, ← hspec]
  push_cast at hD ⊢
  rw [prod_mul_distrib] at hD ⊢
  simp only [mul_pow, prod_mul_distrib]
  obtain ⟨hA, hF⟩ := mul_ne_zero_iff.mp hD
  field_simp

-- The exponential formula for partial Bell polynomials:
-- `B_{n,k}(y) = n!/k! [X^n] (∑_{j ≥ 1} y_j X^j / j!)^k`.
theorem partialBellPolynomial_eq_coeff (y : ℕ → ℝ) (n k : ℕ) :
    MetaMathlibExt.partialBellPolynomial n k y =
      n.factorial / k.factorial * coeff n (weightSeries y ^ k) := by
  have h := partialBell_eq_sum (fun j => y j / j.factorial) n k
  have hy : (fun j => (j.factorial : ℝ) * (y j / j.factorial)) = y := by
    funext j
    have : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    field_simp
  rw [← coeff_series_pow_eq_sum (fun j => y j / j.factorial) n k, hy] at h
  rw [weightSeries, ← h]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

end EGF

section PartitionSeries

theorem constantCoeff_weightSeries (φ : ℕ → ℝ) : constantCoeff (weightSeries φ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, weightSeries, series, coeff_mk]
  simp

theorem hasSubst_weightSeries (φ : ℕ → ℝ) : HasSubst (weightSeries φ) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_weightSeries φ)

-- `Z_θ = exp(θ F)` as a formal power series.
noncomputable def partitionSeries (φ : ℕ → ℝ) (θ : ℝ) : ℝ⟦X⟧ :=
  (rescale θ (exp ℝ)).subst (weightSeries φ)

theorem partitionSeries_add (φ : ℕ → ℝ) (a b : ℝ) :
    partitionSeries φ (a + b) = partitionSeries φ a * partitionSeries φ b := by
  rw [partitionSeries, partitionSeries, partitionSeries, ← subst_mul (hasSubst_weightSeries φ),
    exp_mul_exp_eq_exp_add]

theorem partitionSeries_zero (φ : ℕ → ℝ) : partitionSeries φ 0 = 1 := by
  rw [partitionSeries, rescale_zero_apply, constantCoeff_exp, map_one,
    ← coe_substAlgHom (hasSubst_weightSeries φ), map_one]

theorem partitionSeries_pow (φ : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    partitionSeries φ θ ^ n = partitionSeries φ (n * θ) := by
  induction n with
  | zero => simp [partitionSeries_zero]
  | succ n ih => rw [pow_succ, ih, ← partitionSeries_add]; push_cast; ring_nf

theorem coeff_weightSeries_pow_of_lt (φ : ℕ → ℝ) {k d : ℕ} (h : k < d) :
    coeff k (weightSeries φ ^ d) = 0 :=
  coeff_of_lt_order k (lt_of_lt_of_le (by exact_mod_cast h)
    (le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_weightSeries φ)))

theorem coeff_partitionSeries (φ : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    coeff k (partitionSeries φ θ) =
      ∑ d ∈ range (k + 1), θ ^ d / d.factorial * coeff k (weightSeries φ ^ d) := by
  rw [partitionSeries, coeff_subst' (hasSubst_weightSeries φ)]
  rw [finsum_eq_sum_of_support_subset (s := range (k + 1))]
  · refine sum_congr rfl fun d _ => ?_
    rw [coeff_rescale, coeff_exp, smul_eq_mul]
    simp [div_eq_mul_inv]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio]
    by_contra hlt
    exact hd (by rw [coeff_weightSeries_pow_of_lt φ (by omega), smul_zero])

theorem sigma_eq_coeff (φ : ℕ → ℝ) (k : ℕ) (θ : ℝ) :
    sigma φ k θ = k.factorial * coeff k (partitionSeries φ θ) := by
  rw [sigma, coeff_partitionSeries, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [partialBellPolynomial_eq_coeff]
  have : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  field_simp

-- The binomial convolution `σ_k(a+b) = ∑_j C(k,j) σ_j(a) σ_{k-j}(b)`, Eq. (6).
theorem sigma_add (φ : ℕ → ℝ) (k : ℕ) (a b : ℝ) :
    sigma φ k (a + b) =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * sigma φ j a * sigma φ (k - j) b := by
  rw [sigma_eq_coeff, partitionSeries_add, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  dsimp only
  rw [sigma_eq_coeff, sigma_eq_coeff, Nat.cast_choose ℝ hjk]
  have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
  field_simp

theorem sigma_zero_left (φ : ℕ → ℝ) (θ : ℝ) : sigma φ 0 θ = 1 := by
  rw [sigma_eq_coeff, coeff_partitionSeries]
  simp

end PartitionSeries

section Tuples

-- Coefficient of a power of a series as a sum over tuples.
theorem coeff_pow_eq_sum_antidiagonalTuple (f : ℝ⟦X⟧) (n k : ℕ) :
    coeff k (f ^ n) =
      ∑ w ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, coeff (w i) f := by
  rw [← Fin.prod_const, coeff_prod]
  refine Finset.sum_nbij' (fun l => ⇑l) (fun w => Finsupp.equivFunOnFinite.symm w) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_finsuppAntidiag] at hl
    rw [Finset.Nat.mem_antidiagonalTuple]
    exact hl.1
  · intro w hw
    rw [Finset.Nat.mem_antidiagonalTuple] at hw
    rw [mem_finsuppAntidiag]
    refine ⟨by simpa using hw, by simp⟩
  · intro l _
    simp
  · intro w _
    simp
  · intro l _
    rfl

end Tuples

section Abundance

-- Gibbs–Poisson weight `σ_k(θ) x^k / k!`.
noncomputable def gpWeight (φ : ℕ → ℝ) (θ x : ℝ) (k : ℕ) : ℝ :=
  sigma φ k θ * x ^ k / k.factorial

-- `φ(x) = ∑_{m ≥ 1} φ_m x^m / m!`.
noncomputable def weightFun (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, φ (m + 1) * x ^ (m + 1) / (m + 1).factorial

theorem gpWeight_zero (φ : ℕ → ℝ) (θ x : ℝ) : gpWeight φ θ x 0 = 1 := by
  simp [gpWeight, sigma_zero_left]

theorem tsum_ofReal_gpWeight_ne_zero (φ : ℕ → ℝ) (θ x : ℝ) :
    ∑' k, ENNReal.ofReal (gpWeight φ θ x k) ≠ 0 := by
  intro h
  have := tsum_eq_zero_iff.mp h 0
  rw [gpWeight_zero, ENNReal.ofReal_one] at this
  exact one_ne_zero this

/-- **Gibbs–Poisson abundance law.** For a real sequence $(\phi_m)_{m \ge 1}$ and real
numbers $\theta$ and $x$, the law on $\{0, 1, 2, \dots\}$ that gives each $k$ a probability
proportional to $\max(\sigma_k(\theta) x^k / k!, 0)$ when these numbers have a finite sum, and
the point mass at $0$ when they do not.

Source: introduced here, for the abundance $\xi$ with
$P(\xi = k) = \sigma_k(\theta) x^k / (Z_\theta(x)\, k!)$ of T. Huillet and S. Martínez,
*Occupancy distributions arising in sampling from Gibbs-Poisson abundance models*, J. Stat.
Phys. 153 (2013) 763–800, numbering of arXiv:1307.3000v2 (the version read), Section 2.2,
p. 6, which is stated there for $\phi_m \ge 0$ with $\phi_1 > 0$, for $\theta > 0$ and for
$0 < x < x_0$, where $x_0 > 0$ is the radius of convergence of
$\phi(x) = \sum_{m \ge 1} \phi_m x^m / m!$ (Sections 2.1–2.2, pp. 3–6). -/
noncomputable def gpLaw (φ : ℕ → ℝ) (θ x : ℝ) : PMF ℕ :=
  if h : ∑' k, ENNReal.ofReal (gpWeight φ θ x k) ≠ ⊤ then
    PMF.normalize (fun k => ENNReal.ofReal (gpWeight φ θ x k))
      (tsum_ofReal_gpWeight_ne_zero φ θ x) h
  else PMF.pure 0

theorem coeff_weightSeries (φ : ℕ → ℝ) (m : ℕ) :
    coeff m (weightSeries φ) = if m = 0 then 0 else φ m / m.factorial := by
  rw [weightSeries, series, coeff_mk]

theorem coeff_weightSeries_pow_nonneg {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) (d k : ℕ) :
    0 ≤ coeff k (weightSeries φ ^ d) := by
  induction d generalizing k with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    refine sum_nonneg fun p _ => mul_nonneg (ih _) ?_
    rw [coeff_weightSeries]
    split_ifs with h
    · exact le_rfl
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hj]
      exact div_nonneg (hφ j) (Nat.cast_nonneg _)

private theorem ennreal_tsum_mul_tsum (a b : ℕ → ENNReal) :
    (∑' i, a i) * (∑' j, b j) = ∑' n, ∑ p ∈ antidiagonal n, a p.1 * b p.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_prod (f := fun i j => a i * b j),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← Finset.tsum_subtype (antidiagonal n) (fun p => a p.1 * b p.2)]
  rfl

private theorem tsum_ofReal_coeff_mul {f g : ℝ⟦X⟧} (hf : ∀ k, 0 ≤ coeff k f)
    (hg : ∀ k, 0 ≤ coeff k g) {x : ℝ} (hx : 0 ≤ x) :
    ∑' k, ENNReal.ofReal (coeff k (f * g) * x ^ k) =
      (∑' k, ENNReal.ofReal (coeff k f * x ^ k)) *
        ∑' k, ENNReal.ofReal (coeff k g * x ^ k) := by
  rw [ennreal_tsum_mul_tsum]
  refine tsum_congr fun k => ?_
  rw [coeff_mul, sum_mul, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun p hp => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (hf _) (pow_nonneg hx _))]
    congr 1
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  · intro p _
    exact mul_nonneg (mul_nonneg (hf _) (hg _)) (pow_nonneg hx _)

private theorem tsum_ofReal_coeff_weightSeries_pow {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) {x : ℝ}
    (hx : 0 ≤ x) (d : ℕ) :
    ∑' k, ENNReal.ofReal (coeff k (weightSeries φ ^ d) * x ^ k) =
      (∑' k, ENNReal.ofReal (coeff k (weightSeries φ) * x ^ k)) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [coeff_one, hk]
  | succ d ih =>
    rw [pow_succ, tsum_ofReal_coeff_mul (coeff_weightSeries_pow_nonneg hφ d)
      (fun k => by simpa using coeff_weightSeries_pow_nonneg hφ 1 k) hx, ih, pow_succ]

theorem weightFun_nonneg {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ weightFun φ x :=
  tsum_nonneg fun _ => div_nonneg (mul_nonneg (hφ _) (pow_nonneg hx _)) (Nat.cast_nonneg _)

private theorem tsum_ofReal_coeff_weightSeries {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) {x : ℝ}
    (hx : 0 ≤ x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial) :
    ∑' k, ENNReal.ofReal (coeff k (weightSeries φ) * x ^ k) =
      ENNReal.ofReal (weightFun φ x) := by
  rw [tsum_eq_zero_add' (CompleteLattice.summable (f := fun m : ℕ =>
      ENNReal.ofReal (coeff (m + 1) (weightSeries φ) * x ^ (m + 1)))), weightFun,
    ENNReal.ofReal_tsum_of_nonneg
      (fun m => div_nonneg (mul_nonneg (hφ _) (pow_nonneg hx _)) (Nat.cast_nonneg _)) hsum]
  simp only [coeff_weightSeries, Nat.add_one_ne_zero, ↓reduceIte, zero_mul, ENNReal.ofReal_zero,
    zero_add]
  refine tsum_congr fun m => ?_
  congr 1
  ring

theorem tsum_ofReal_gpWeight {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) {θ x : ℝ} (hθ : 0 ≤ θ)
    (hx : 0 ≤ x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial) :
    ∑' k, ENNReal.ofReal (gpWeight φ θ x k) =
      ENNReal.ofReal (Real.exp (θ * weightFun φ x)) := by
  have hw : ∀ k, ENNReal.ofReal (gpWeight φ θ x k) =
      ∑' d, ENNReal.ofReal (θ ^ d / d.factorial) *
        ENNReal.ofReal (coeff k (weightSeries φ ^ d) * x ^ k) := by
    intro k
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h1 : gpWeight φ θ x k = ∑ d ∈ range (k + 1),
        θ ^ d / d.factorial * (coeff k (weightSeries φ ^ d) * x ^ k) := by
      rw [gpWeight, sigma_eq_coeff, coeff_partitionSeries, mul_sum, sum_mul, sum_div]
      refine sum_congr rfl fun d _ => ?_
      field_simp
    rw [h1, ENNReal.ofReal_sum_of_nonneg, tsum_eq_sum (s := range (k + 1))]
    · refine sum_congr rfl fun d _ => ?_
      exact ENNReal.ofReal_mul (div_nonneg (pow_nonneg hθ _) (Nat.cast_nonneg _))
    · intro d hd
      rw [mem_range, not_lt] at hd
      rw [coeff_weightSeries_pow_of_lt φ (by omega), zero_mul, ENNReal.ofReal_zero, mul_zero]
    · intro d _
      exact mul_nonneg (div_nonneg (pow_nonneg hθ _) (Nat.cast_nonneg _))
        (mul_nonneg (coeff_weightSeries_pow_nonneg hφ _ _) (pow_nonneg hx _))
  simp_rw [hw]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, tsum_ofReal_coeff_weightSeries_pow hφ hx,
    tsum_ofReal_coeff_weightSeries hφ hx hsum]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ENNReal.ofReal_tsum_of_nonneg
    (fun d => div_nonneg (pow_nonneg (mul_nonneg hθ (weightFun_nonneg hφ hx)) _)
      (Nat.cast_nonneg _)) (Real.summable_pow_div_factorial _)]
  refine tsum_congr fun d => ?_
  rw [← ENNReal.ofReal_pow (weightFun_nonneg hφ hx),
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hθ _) (Nat.cast_nonneg _)), mul_pow]
  congr 1
  ring

theorem gpLaw_apply {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x)
    (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial) (k : ℕ) :
    gpLaw φ θ x k =
      ENNReal.ofReal (gpWeight φ θ x k / Real.exp (θ * weightFun φ x)) := by
  have h := tsum_ofReal_gpWeight hφ hθ hx hsum
  have hne : ∑' k, ENNReal.ofReal (gpWeight φ θ x k) ≠ ⊤ := by
    rw [h]
    exact ENNReal.ofReal_ne_top
  rw [gpLaw, dite_eq_left hne, PMF.normalize_apply, h, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    div_eq_mul_inv]

end Abundance

section Sample

theorem coeff_weightSeries_pow_self (φ : ℕ → ℝ) (k : ℕ) :
    coeff k (weightSeries φ ^ k) = φ 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul, sum_eq_single (k, 1)]
    · rw [ih, coeff_weightSeries]
      simp [pow_succ]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases lt_trichotomy i k with hlt | heq | hgt
      · rw [coeff_weightSeries_pow_of_lt φ hlt, zero_mul]
      · subst heq
        exact absurd (by simp; omega) hne
      · have hj : j = 0 := by omega
        rw [hj, coeff_weightSeries]
        simp
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

theorem sigma_pos {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (k : ℕ) {θ : ℝ}
    (hθ : 0 < θ) : 0 < sigma φ k θ := by
  rw [sigma_eq_coeff, coeff_partitionSeries]
  refine mul_pos (Nat.cast_pos.mpr k.factorial_pos) ?_
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun d => θ ^ d / d.factorial *
    coeff k (weightSeries φ ^ d)) (fun d _ => mul_nonneg (div_nonneg (pow_nonneg hθ.le _)
      (Nat.cast_nonneg _)) (coeff_weightSeries_pow_nonneg hφ _ _)) (self_mem_range_succ k))
  rw [coeff_weightSeries_pow_self]
  positivity

theorem gpWeight_nonneg {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) {θ x : ℝ}
    (hθ : 0 < θ) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ gpWeight φ θ x k :=
  div_nonneg (mul_nonneg (sigma_pos hφ hφ1 _ hθ).le (pow_nonneg hx _)) (Nat.cast_nonneg _)

/-- **Gibbs–Poisson $k$-sample.** For natural numbers $n$ and $k$, the law on
$\{0, 1, 2, \dots\}^n$ of $(\xi_1, \dots, \xi_n)$ conditioned on $\xi_1 + \dots + \xi_n = k$,
for independent $\xi_1, \dots, \xi_n$ with the Gibbs–Poisson abundance law: the measure that
gives each set $A$ the mass
$P((\xi_1, \dots, \xi_n) \in A,\ \xi_1 + \dots + \xi_n = k) / P(\xi_1 + \dots + \xi_n = k)$,
read as $0$ when $P(\xi_1 + \dots + \xi_n = k) = 0$.

Source: introduced here, for the occupancy vector $K_{n,k}$ of T. Huillet and S. Martínez,
*Occupancy distributions arising in sampling from Gibbs-Poisson abundance models*, J. Stat.
Phys. 153 (2013) 763–800, numbering of arXiv:1307.3000v2 (the version read), Section 2.3,
p. 6, which is stated there for Gibbs–Poisson abundances with $\phi_m \ge 0$, $\phi_1 > 0$,
$\theta > 0$ and $0 < x < x_0$ (Sections 2.1–2.3, pp. 3–6). -/
noncomputable def sampleLaw (φ : ℕ → ℝ) (θ x : ℝ) (n k : ℕ) : Measure (Fin n → ℕ) :=
  (Measure.pi fun _ : Fin n => (gpLaw φ θ x).toMeasure)[|{v | ∑ i, v i = k}]

theorem sum_prod_sigma_div (φ : ℕ → ℝ) (θ : ℝ) (n k : ℕ) :
    ∑ w ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, sigma φ (w i) θ / (w i).factorial =
      sigma φ k (n * θ) / k.factorial := by
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hc : ∀ j, sigma φ j θ / j.factorial = coeff j (partitionSeries φ θ) := by
    intro j
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [sigma_eq_coeff]
    field_simp
  simp_rw [hc]
  rw [← coeff_pow_eq_sum_antidiagonalTuple, partitionSeries_pow, sigma_eq_coeff]
  field_simp

theorem sampleLaw_singleton {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) {θ x : ℝ}
    (hθ : 0 < θ) (hx : 0 < x)
    (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n k : ℕ} (hn : 0 < n) {v : Fin n → ℕ} (hv : ∑ i, v i = k) :
    sampleLaw φ θ x n k {v} =
      ENNReal.ofReal (k.factorial / sigma φ k (n * θ) *
        ∏ i, sigma φ (v i) θ / (v i).factorial) := by
  set Z := Real.exp (θ * weightFun φ x) with hZ
  have hZpos : 0 < Z := Real.exp_pos _
  have hS : {w : Fin n → ℕ | ∑ i, w i = k} = ↑(Finset.Nat.antidiagonalTuple n k) := by
    ext w
    simp [Finset.Nat.mem_antidiagonalTuple]
  have hpt : ∀ w : Fin n → ℕ,
      (Measure.pi fun _ : Fin n => (gpLaw φ θ x).toMeasure) {w} =
        ENNReal.ofReal (∏ i, gpWeight φ θ x (w i) / Z) := by
    intro w
    rw [← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg]
    · refine prod_congr rfl fun i _ => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        gpLaw_apply hφ hθ.le hx.le hsum]
    · intro i _
      exact div_nonneg (div_nonneg (mul_nonneg (sigma_pos hφ hφ1 _ hθ).le
        (pow_nonneg hx.le _)) (Nat.cast_nonneg _)) hZpos.le
  have hprod : ∀ w ∈ Finset.Nat.antidiagonalTuple n k,
      ∏ i, gpWeight φ θ x (w i) / Z = x ^ k / Z ^ n * ∏ i, sigma φ (w i) θ / (w i).factorial := by
    intro w hw
    rw [Finset.Nat.mem_antidiagonalTuple] at hw
    simp only [gpWeight]
    rw [show (fun i => sigma φ (w i) θ * x ^ (w i) / ((w i).factorial : ℝ) / Z) =
        fun i => (sigma φ (w i) θ / (w i).factorial) * x ^ (w i) * Z⁻¹ from by
      funext i; ring]
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hw, prod_const, card_univ,
      Fintype.card_fin, inv_pow]
    ring
  rw [sampleLaw, cond_apply (Set.to_countable _).measurableSet,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hv), hpt, hS,
    ← sum_measure_singleton]
  simp_rw [hpt]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (f := fun w : Fin n → ℕ => ∏ i : Fin n, gpWeight φ θ x (w i) / Z)
    (fun w _ => prod_nonneg fun i _ => div_nonneg (gpWeight_nonneg hφ hφ1 hθ hx.le _) hZpos.le)]
  rw [sum_congr rfl hprod, hprod v (Finset.Nat.mem_antidiagonalTuple.mpr hv), ← mul_sum,
    sum_prod_sigma_div]
  have hσ : 0 < sigma φ k (n * θ) := sigma_pos hφ hφ1 k (mul_pos (Nat.cast_pos.mpr hn) hθ)
  have hden : 0 < x ^ k / Z ^ n * (sigma φ k (n * θ) / k.factorial) := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden.le)]
  congr 1
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

theorem sampleLaw_singleton_of_ne {φ : ℕ → ℝ} {θ x : ℝ} {n k : ℕ} {v : Fin n → ℕ}
    (hv : ∑ i, v i ≠ k) : sampleLaw φ θ x n k {v} = 0 := by
  rw [sampleLaw, cond_apply (Set.to_countable _).measurableSet]
  have : {w : Fin n → ℕ | ∑ i, w i = k} ∩ {v} = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro h rfl
    exact hv h
  rw [this, measure_empty, mul_zero]

-- The sample law does not depend on the tilt `x`.
theorem sampleLaw_indep {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) {θ x x' : ℝ}
    (hθ : 0 < θ) (hx : 0 < x) (hx' : 0 < x')
    (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    (hsum' : Summable fun m : ℕ => φ (m + 1) * x' ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    sampleLaw φ θ x n k = sampleLaw φ θ x' n k := by
  refine Measure.ext_of_singleton fun v => ?_
  by_cases hv : ∑ i, v i = k
  · rw [sampleLaw_singleton hφ hφ1 hθ hx hsum hn hv,
      sampleLaw_singleton hφ hφ1 hθ hx' hsum' hn hv]
  · rw [sampleLaw_singleton_of_ne hv, sampleLaw_singleton_of_ne hv]

end Sample

section Occupancy

/-- **Number of species seen in a Gibbs–Poisson occupancy vector.** For a vector
$v \in \{0, 1, 2, \dots\}^n$, the number $\#\{i : v_i \neq 0\}$ of its nonzero entries, that
is, of occupied boxes.

Source: T. Huillet and S. Martínez, *Occupancy distributions arising in sampling from
Gibbs-Poisson abundance models*, J. Stat. Phys. 153 (2013) 763–800, numbering of
arXiv:1307.3000v2 (the version read), Section 2.3, p. 9, where
$P_{n,k} = \sum_{m=1}^{n} I(K_{n,k}(m) > 0)$ counts the nonempty boxes of the $k$-sample. -/
def occupiedCount {n : ℕ} (v : Fin n → ℕ) : ℕ := #{i | v i ≠ 0}

-- The occupancies of the occupied boxes, in box order.
def occupied {n : ℕ} (v : Fin n → ℕ) : List ℕ := (List.ofFn v).filter (fun b => b ≠ 0)

theorem occupiedCount_cons {n : ℕ} (a : ℕ) (w : Fin n → ℕ) :
    occupiedCount (Fin.cons a w : Fin (n + 1) → ℕ) =
      (if a = 0 then 0 else 1) + occupiedCount w := by
  simp only [occupiedCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases ha : a = 0 <;> simp [ha]

theorem occupied_cons {n : ℕ} (a : ℕ) (w : Fin n → ℕ) :
    occupied (Fin.cons a w : Fin (n + 1) → ℕ) =
      if a = 0 then occupied w else a :: occupied w := by
  simp only [occupied, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases ha : a = 0 <;> simp [ha]

theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (n k : ℕ)
    (f : (Fin (n + 1) → ℕ) → M) :
    ∑ v ∈ Finset.Nat.antidiagonalTuple (n + 1) k, f v =
      ∑ a ∈ range (k + 1), ∑ w ∈ Finset.Nat.antidiagonalTuple n (k - a), f (Fin.cons a w) := by
  rw [← Finset.sum_sigma (range (k + 1)) (fun a => Finset.Nat.antidiagonalTuple n (k - a))
    (fun s => f (Fin.cons s.1 s.2))]
  refine Finset.sum_nbij' (fun v => ⟨v 0, Fin.tail v⟩) (fun s => Fin.cons s.1 s.2)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hv
    simp only [Finset.mem_sigma, mem_range, Finset.Nat.mem_antidiagonalTuple, Fin.tail]
    omega
  · rintro ⟨a, w⟩ hs
    simp only [Finset.mem_sigma, mem_range, Finset.Nat.mem_antidiagonalTuple] at hs
    simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_cons]
    omega
  · intro v _
    exact Fin.cons_self_tail v
  · rintro ⟨a, w⟩ _
    simp
  · intro v _
    rw [Fin.cons_self_tail]

theorem sum_occupiedCount_eq (w : ℕ → ℝ) (hw0 : w 0 = 1) (n : ℕ) : ∀ k p : ℕ,
    ∑ v ∈ Finset.Nat.antidiagonalTuple n k with occupiedCount v = p, ∏ i, w (v i) =
      n.choose p * coeff k (series w ^ p) := by
  induction n with
  | zero =>
    intro k p
    rcases k with _ | k
    · rcases p with _ | p
      · simp [occupiedCount]
      · simp [occupiedCount]
    · rcases p with _ | p
      · simp [coeff_one]
      · simp
  | succ n ih =>
    intro k p
    rw [Finset.sum_filter, sum_antidiagonalTuple_succ, sum_range_succ']
    simp only [occupiedCount_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Nat.add_one_ne_zero, ↓reduceIte, zero_add, hw0, one_mul, Nat.sub_zero]
    rw [← Finset.sum_filter, ih k p]
    rcases p with _ | q
    · have h0 : ∀ a, ∑ w' ∈ Finset.Nat.antidiagonalTuple n (k - (a + 1)),
          (if 1 + occupiedCount w' = 0 then w (a + 1) * ∏ i, w (w' i) else 0) = 0 := by
        intro a
        refine sum_eq_zero fun w' _ => ?_
        rw [ite_eq_right (by omega)]
      simp_rw [h0]
      simp
    · have h1 : ∀ a, ∑ w' ∈ Finset.Nat.antidiagonalTuple n (k - (a + 1)),
          (if 1 + occupiedCount w' = q + 1 then w (a + 1) * ∏ i, w (w' i) else 0) =
            w (a + 1) * (n.choose q * coeff (k - (a + 1)) (series w ^ q)) := by
        intro a
        rw [← ih (k - (a + 1)) q, mul_sum, sum_filter]
        refine sum_congr rfl fun w' _ => ?_
        by_cases h : occupiedCount w' = q
        · rw [ite_eq_left (by omega), ite_eq_left h]
        · simp [h, show ¬(1 + occupiedCount w' = q + 1) by omega]
      have h2 : coeff k (series w ^ (q + 1)) =
          ∑ a ∈ range k, w (a + 1) * coeff (k - (a + 1)) (series w ^ q) := by
        rw [pow_succ', coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
        simp [series, coeff_mk]
      simp_rw [h1, mul_left_comm (w _) ((n.choose q : ℝ))]
      rw [← mul_sum, ← h2, Nat.choose_succ_succ']
      push_cast
      ring

-- `l` is a composition of `k`.
def IsComposition (k : ℕ) (l : List ℕ) : Prop := (∀ b ∈ l, 0 < b) ∧ l.sum = k

instance (k : ℕ) (l : List ℕ) : Decidable (IsComposition k l) := by
  unfold IsComposition; infer_instance

theorem sum_occupied_eq (w : ℕ → ℝ) (hw0 : w 0 = 1) (n : ℕ) : ∀ (k : ℕ) (l : List ℕ),
    ∑ v ∈ Finset.Nat.antidiagonalTuple n k with occupied v = l, ∏ i, w (v i) =
      n.choose l.length * (if IsComposition k l then (l.map w).prod else 0) := by
  induction n with
  | zero =>
    intro k l
    rcases k with _ | k
    · rcases l with _ | ⟨b, l⟩
      · simp [occupied, IsComposition]
      · simp [occupied]
    · rcases l with _ | ⟨b, l⟩
      · simp [IsComposition]
      · simp
  | succ n ih =>
    intro k l
    rw [Finset.sum_filter, sum_antidiagonalTuple_succ, sum_range_succ']
    simp only [occupied_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Nat.add_one_ne_zero, ↓reduceIte, hw0, one_mul, Nat.sub_zero]
    rw [← Finset.sum_filter, ih k l]
    rcases l with _ | ⟨b, t⟩
    · have h0 : ∀ a, ∑ w' ∈ Finset.Nat.antidiagonalTuple n (k - (a + 1)),
          (if (a + 1) :: occupied w' = [] then w (a + 1) * ∏ i, w (w' i) else 0) = 0 :=
        fun a => sum_eq_zero fun w' _ => ite_eq_right (List.cons_ne_nil _ _)
      simp_rw [h0]
      simp
    · have h1 : ∀ a ∈ range k, ∑ w' ∈ Finset.Nat.antidiagonalTuple n (k - (a + 1)),
          (if (a + 1) :: occupied w' = b :: t then w (a + 1) * ∏ i, w (w' i) else 0) =
            if a + 1 = b then w b * (n.choose t.length *
              (if IsComposition (k - b) t then (t.map w).prod else 0)) else 0 := by
        intro a _
        by_cases hab : a + 1 = b
        · subst hab
          rw [ite_eq_left rfl, ← ih (k - (a + 1)) t, mul_sum, sum_filter]
          refine sum_congr rfl fun w' _ => ?_
          by_cases h : occupied w' = t
          · rw [ite_eq_left (by rw [h]), ite_eq_left h]
          · simp [h]
        · rw [ite_eq_right hab]
          exact sum_eq_zero fun w' _ => ite_eq_right (by simp [hab])
      rw [sum_congr rfl h1]
      rcases b with _ | c
      · have hn : ¬IsComposition k (0 :: t) := fun h =>
          absurd (h.1 0 List.mem_cons_self) (lt_irrefl 0)
        simp [hn]
      · simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_range]
        by_cases hP : IsComposition k ((c + 1) :: t)
        · have hck : c < k := by
            have := hP.2
            rw [List.sum_cons] at this
            omega
          have ht : IsComposition (k - (c + 1)) t := by
            refine ⟨fun b hb => hP.1 b (List.mem_cons_of_mem _ hb), ?_⟩
            have := hP.2
            rw [List.sum_cons] at this
            omega
          rw [ite_eq_left hck, ite_eq_left ht, ite_eq_left hP, List.length_cons,
            Nat.choose_succ_succ',
            List.map_cons, List.prod_cons]
          push_cast
          ring
        · have hz : ¬(c < k ∧ IsComposition (k - (c + 1)) t) := by
            rintro ⟨hck, ht⟩
            refine hP ⟨fun b hb => ?_, ?_⟩
            · rcases List.mem_cons.mp hb with rfl | hb
              · exact Nat.succ_pos _
              · exact ht.1 b hb
            · rw [List.sum_cons, ht.2]
              omega
          rw [ite_eq_right hP]
          by_cases hck : c < k
          · rw [ite_eq_left hck, ite_eq_right (fun ht => hz ⟨hck, ht⟩)]
            simp
          · rw [ite_eq_right hck]
            simp

end Occupancy

section CountLaw

variable {φ : ℕ → ℝ} {θ x : ℝ}

theorem sampleLaw_apply (φ : ℕ → ℝ) (θ x : ℝ) (n k : ℕ) (A : Set (Fin n → ℕ))
    [DecidablePred (· ∈ A)] :
    sampleLaw φ θ x n k A =
      ∑ v ∈ Finset.Nat.antidiagonalTuple n k with v ∈ A, sampleLaw φ θ x n k {v} := by
  have hS : MeasurableSet {w : Fin n → ℕ | ∑ i, w i = k} := (Set.to_countable _).measurableSet
  rw [sampleLaw, ← cond_inter_self hS A]
  have : {w : Fin n → ℕ | ∑ i, w i = k} ∩ A =
      ↑((Finset.Nat.antidiagonalTuple n k).filter (· ∈ A)) := by
    ext w
    simp [Finset.Nat.mem_antidiagonalTuple]
  rw [this, ← sum_measure_singleton]

theorem gpWeight_pos (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ) (hx : 0 < x) (k : ℕ) :
    0 < gpWeight φ θ x k :=
  div_pos (mul_pos (sigma_pos hφ hφ1 _ hθ) (pow_pos hx _)) (Nat.cast_pos.mpr k.factorial_pos)

theorem isProbabilityMeasure_sampleLaw (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : IsProbabilityMeasure (sampleLaw φ θ x n k) := by
  refine cond_isProbabilityMeasure_of_finite ?_ (measure_ne_top _ _)
  intro h0
  have hv : (Pi.single (⟨0, hn⟩ : Fin n) k : Fin n → ℕ) ∈ {w : Fin n → ℕ | ∑ i, w i = k} := by
    simp
  have h1 := measure_mono_null (Set.singleton_subset_iff.mpr hv) h0
  rw [← Set.univ_pi_singleton, Measure.pi_pi, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, _, hi⟩ := h1
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    gpLaw_apply hφ hθ.le hx.le hsum, ENNReal.ofReal_eq_zero] at hi
  exact absurd hi (not_le.mpr (div_pos (gpWeight_pos hφ hφ1 hθ hx _) (Real.exp_pos _)))

-- `[X^j] (Z_θ - 1)` is `σ_j(θ)/j!` for `j ≥ 1`.
theorem series_sigma_eq (φ : ℕ → ℝ) (θ : ℝ) :
    series (fun j => sigma φ j θ / j.factorial) = partitionSeries φ θ - 1 := by
  ext j
  rw [series, coeff_mk, map_sub, coeff_one]
  rcases j with _ | j
  · have h := sigma_eq_coeff φ 0 θ
    rw [sigma_zero_left, Nat.factorial_zero, Nat.cast_one, one_mul] at h
    simp [← h]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
    have hj : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
    rw [sigma_eq_coeff]
    field_simp

-- The law of the number of occupied boxes.
theorem sampleLaw_occupiedCount (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ) (hx : 0 < x)
    (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k p : ℕ) :
    (sampleLaw φ θ x n k).real {v | occupiedCount v = p} =
      n.choose p * k.factorial / sigma φ k (n * θ) *
        coeff k (series (fun j => sigma φ j θ / j.factorial) ^ p) := by
  have hσ : 0 < sigma φ k (n * θ) := sigma_pos hφ hφ1 k (mul_pos (Nat.cast_pos.mpr hn) hθ)
  have hnn : ∀ v : Fin n → ℕ, 0 ≤ k.factorial / sigma φ k (n * θ) *
      ∏ i, sigma φ (v i) θ / (v i).factorial := fun v =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hσ.le) (prod_nonneg fun i _ =>
      div_nonneg (sigma_pos hφ hφ1 _ hθ).le (Nat.cast_nonneg _))
  rw [measureReal_def, sampleLaw_apply]
  simp only [Set.mem_ofPred_eq]
  rw [sum_congr rfl (fun v hv => sampleLaw_singleton hφ hφ1 hθ hx hsum hn
    (Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp hv).1)),
    ← ENNReal.ofReal_sum_of_nonneg (fun v _ => hnn v),
    ENNReal.toReal_ofReal (sum_nonneg fun v _ => hnn v), ← mul_sum,
    sum_occupiedCount_eq (fun j => sigma φ j θ / j.factorial) (by simp [sigma_zero_left]) n k p]
  ring

-- The law of the number of occupied boxes through Bell polynomials, Eq. (16).
theorem sampleLaw_occupiedCount_eq_bell (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k p : ℕ) :
    (sampleLaw φ θ x n k).real {v | occupiedCount v = p} =
      n.descFactorial p *
        MetaMathlibExt.partialBellPolynomial k p (fun j => sigma φ j θ) / sigma φ k (n * θ) := by
  rw [sampleLaw_occupiedCount hφ hφ1 hθ hx hsum hn, partialBellPolynomial_eq_coeff,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  rw [weightSeries]
  push_cast
  field_simp

theorem coeff_sub_one_pow (f : ℝ⟦X⟧) (k p : ℕ) :
    coeff k ((f - 1) ^ p) =
      ∑ m ∈ range (p + 1), (-1) ^ (p - m) * p.choose m * coeff k (f ^ m) := by
  rw [sub_eq_add_neg, ← map_one (C (R := ℝ)), ← map_neg, add_pow, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← map_pow, ← map_natCast (C (R := ℝ)), mul_assoc, ← map_mul, coeff_mul_C]
  ring

theorem sigma_zero_right (φ : ℕ → ℝ) {k : ℕ} (hk : 0 < k) : sigma φ k 0 = 0 := by
  rw [sigma_eq_coeff, partitionSeries_zero, coeff_one, ite_eq_right hk.ne', mul_zero]

-- The alternating-sum form, Eq. (19).
theorem sampleLaw_occupiedCount_eq_sum (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k) (p : ℕ) :
    (sampleLaw φ θ x n k).real {v | occupiedCount v = p} =
      n.choose p * ∑ q ∈ Finset.Icc 1 p,
        (-1) ^ (p - q) * p.choose q * sigma φ k (q * θ) / sigma φ k (n * θ) := by
  rw [sampleLaw_occupiedCount hφ hφ1 hθ hx hsum hn, series_sigma_eq, coeff_sub_one_pow,
    sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  simp only [pow_zero, coeff_one, ite_eq_right hk.ne', mul_zero, add_zero]
  have hk' : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [partitionSeries_pow, add_comm 1 m, sigma_eq_coeff φ k (((m + 1 : ℕ) : ℝ) * θ)]
  field_simp

end CountLaw

section Stirling

-- `B_{k,j}(σ•(θ))` vanishes for `j > k`.
theorem partialBell_sigma_of_lt (φ : ℕ → ℝ) (θ : ℝ) {k j : ℕ} (h : k < j) :
    MetaMathlibExt.partialBellPolynomial k j (fun i => sigma φ i θ) = 0 := by
  rw [partialBellPolynomial_eq_coeff, coeff_weightSeries_pow_of_lt _ h, mul_zero]

-- Corollary 2: `B_{k,p}(σ•(θ)) = ∑_l B_{k,l}(φ•) S_{l,p} θ^l`.
theorem partialBell_sigma_eq (φ : ℕ → ℝ) (θ : ℝ) (k p : ℕ) :
    MetaMathlibExt.partialBellPolynomial k p (fun j => sigma φ j θ) =
      ∑ l ∈ range (k + 1),
        MetaMathlibExt.partialBellPolynomial k l φ * (Nat.stirlingSecond l p : ℝ) * θ ^ l := by
  set B : ℕ → ℝ := fun j => MetaMathlibExt.partialBellPolynomial k j (fun i => sigma φ i θ)
    with hB
  set T : ℕ → ℝ := fun j => ∑ l ∈ range (k + 1),
    MetaMathlibExt.partialBellPolynomial k l φ * (Nat.stirlingSecond l j : ℝ) * θ ^ l with hT
  have key : ∀ q : ℕ, ∑ j ∈ range (q + k + 1), (q.descFactorial j : ℝ) * (B j - T j) = 0 := by
    intro q
    have h1 : sigma φ k (q * θ) = ∑ j ∈ range (q + k + 1), (q.descFactorial j : ℝ) * T j := by
      rw [sigma]
      have hl : ∀ l ∈ range (k + 1), MetaMathlibExt.partialBellPolynomial k l φ * (q * θ) ^ l =
          ∑ j ∈ range (q + k + 1), MetaMathlibExt.partialBellPolynomial k l φ *
            (Nat.stirlingSecond l j : ℝ) * θ ^ l * q.descFactorial j := by
        intro l hl
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
        have hq : ((q : ℝ)) ^ l = ∑ j ∈ range (l + 1),
            (Nat.stirlingSecond l j : ℝ) * q.descFactorial j := by
          exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial q l
        rw [mul_pow, hq, sum_mul, mul_sum]
        rw [← sum_subset (range_subset_range.mpr (by omega : l + 1 ≤ q + k + 1))]
        · refine sum_congr rfl fun j _ => by ring
        · intro j _ hj
          rw [mem_range, not_lt] at hj
          rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
          simp
      rw [sum_congr rfl hl, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [hT, mul_sum]
      refine sum_congr rfl fun l _ => by ring
    have h2 : sigma φ k (q * θ) = ∑ j ∈ range (q + k + 1), (q.descFactorial j : ℝ) * B j := by
      rw [sigma_eq_coeff, ← partitionSeries_pow, show partitionSeries φ θ =
        series (fun j => sigma φ j θ / j.factorial) + 1 by rw [series_sigma_eq]; ring,
        add_pow, map_sum, mul_sum]
      rw [← sum_subset (range_subset_range.mpr (by omega : q + 1 ≤ q + k + 1))]
      · refine sum_congr rfl fun j hj => ?_
        rw [one_pow, mul_one, ← map_natCast (C (R := ℝ)), coeff_mul_C, hB]
        simp only
        rw [partialBellPolynomial_eq_coeff, weightSeries, Nat.descFactorial_eq_factorial_mul_choose]
        have hj' : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        push_cast
        field_simp
      · intro j _ hj
        rw [mem_range, not_lt] at hj
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp
    simp_rw [mul_sub, sum_sub_distrib, ← h1, ← h2, sub_self]
  suffices h : ∀ p, B p = T p from h p
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have h := key p
    rw [sum_eq_single p] at h
    · rw [Nat.descFactorial_self] at h
      have hf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hf)
    · intro j _ hjp
      rcases lt_or_gt_of_ne hjp with hlt | hgt
      · rw [ih j hlt, sub_self, mul_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]
    · intro hp
      exact absurd (mem_range.mpr (by omega)) hp

end Stirling

section Moments

variable {φ : ℕ → ℝ} {θ x : ℝ}

theorem sampleLaw_singleton_eq_zero {n k : ℕ} {v : Fin n → ℕ}
    (hv : v ∉ Finset.Nat.antidiagonalTuple n k) : sampleLaw φ θ x n k {v} = 0 :=
  sampleLaw_singleton_of_ne fun h => hv (Finset.Nat.mem_antidiagonalTuple.mpr h)

instance (φ : ℕ → ℝ) (θ x : ℝ) (n k : ℕ) : IsFiniteMeasure (sampleLaw φ θ x n k) := by
  unfold sampleLaw
  infer_instance

theorem integrable_sampleLaw {n k : ℕ} (f : (Fin n → ℕ) → ℝ) :
    Integrable f (sampleLaw φ θ x n k) := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable', tsum_eq_sum (s := Finset.Nat.antidiagonalTuple n k)
    (fun v hv => by rw [sampleLaw_singleton_eq_zero hv, mul_zero])]
  exact ENNReal.sum_lt_top.mpr fun v _ => ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top _ _)

theorem integral_sampleLaw {n k : ℕ} (f : (Fin n → ℕ) → ℝ) :
    ∫ v, f v ∂(sampleLaw φ θ x n k) =
      ∑ v ∈ Finset.Nat.antidiagonalTuple n k, (sampleLaw φ θ x n k).real {v} * f v := by
  rw [integral_countable (integrable_sampleLaw f),
    tsum_eq_sum (s := Finset.Nat.antidiagonalTuple n k)]
  · simp only [smul_eq_mul]
  · intro v hv
    rw [measureReal_def, sampleLaw_singleton_eq_zero hv, ENNReal.toReal_zero, zero_smul]

theorem occupiedCount_le {n : ℕ} (v : Fin n → ℕ) : occupiedCount v ≤ n := by
  unfold occupiedCount
  exact (card_filter_le _ _).trans (by simp)

-- An expectation of a function of the number of occupied boxes.
theorem integral_comp_occupiedCount {n k : ℕ} (f : ℕ → ℝ) :
    ∫ v, f (occupiedCount v) ∂(sampleLaw φ θ x n k) =
      ∑ p ∈ range (n + 1), f p * (sampleLaw φ θ x n k).real {v | occupiedCount v = p} := by
  rw [integral_sampleLaw, ← sum_fiberwise_of_maps_to (g := occupiedCount) (t := range (n + 1))
    (fun v _ => mem_range.mpr (Nat.lt_succ_of_le (occupiedCount_le v)))]
  refine sum_congr rfl fun p _ => ?_
  rw [measureReal_def, sampleLaw_apply, ENNReal.toReal_sum
    (fun v _ => measure_ne_top _ _), mul_sum]
  simp only [Set.mem_ofPred_eq]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2, measureReal_def, mul_comm]

theorem sum_mul_choose_mul_pow {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    ∑ p ∈ range (n + 1), (p : R) * n.choose p * y ^ p = n * y * (1 + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ', Nat.add_sub_cancel, add_comm 1 y, add_pow]
    simp only [Nat.cast_zero, zero_mul, add_zero, one_pow, mul_one, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have h := Nat.add_one_mul_choose_eq m p
    have h' : ((p + 1 : ℕ) : R) * ((m + 1).choose (p + 1) : ℕ) =
        ((m + 1 : ℕ) : R) * (m.choose p : ℕ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← h]
    rw [pow_succ, h']
    push_cast
    ring

theorem sum_mul_sub_one_mul_choose_mul_pow {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    ∑ p ∈ range (n + 1), (p : R) * ((p : R) - 1) * n.choose p * y ^ p =
      n * ((n : R) - 1) * y ^ 2 * (1 + y) ^ (n - 2) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hm := sum_mul_choose_mul_pow y m
    have : ∀ p ∈ range (m + 1), ((p + 1 : ℕ) : R) * (((p + 1 : ℕ) : R) - 1) *
        ((m + 1).choose (p + 1) : ℕ) * y ^ (p + 1) =
          ((m + 1 : ℕ) : R) * y * ((p : R) * (m.choose p : ℕ) * y ^ p) := by
      intro p _
      have h := Nat.add_one_mul_choose_eq m p
      have h' : ((p + 1 : ℕ) : R) * ((m + 1).choose (p + 1) : ℕ) =
          ((m + 1 : ℕ) : R) * (m.choose p : ℕ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← h]
      have e : ((p + 1 : ℕ) : R) * (((p + 1 : ℕ) : R) - 1) * ((m + 1).choose (p + 1) : ℕ) =
          (((p + 1 : ℕ) : R) * ((m + 1).choose (p + 1) : ℕ)) * (p : R) := by
        push_cast; ring
      rw [e, h', pow_succ]
      ring
    rw [sum_congr rfl this, ← mul_sum, hm]
    rcases m with _ | m
    · simp
    · rw [show m + 1 + 1 - 2 = m by omega, show m + 1 - 1 = m by omega]
      push_cast
      ring

end Moments

section Moments2

variable {φ : ℕ → ℝ} {θ x : ℝ}

theorem sum_mul_sampleLaw_occupiedCount (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (a : ℕ → ℝ) :
    ∑ p ∈ range (n + 1), a p * (sampleLaw φ θ x n k).real {v | occupiedCount v = p} =
      k.factorial / sigma φ k (n * θ) *
        coeff k (∑ p ∈ range (n + 1), C (a p * n.choose p) *
          (partitionSeries φ θ - 1) ^ p) := by
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sampleLaw_occupiedCount hφ hφ1 hθ hx hsum hn, series_sigma_eq, coeff_C_mul]
  ring

theorem coeff_partitionSeries_pow (φ : ℕ → ℝ) (θ : ℝ) (k m : ℕ) :
    coeff k (partitionSeries φ θ ^ m) = sigma φ k (m * θ) / k.factorial := by
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [partitionSeries_pow, sigma_eq_coeff]
  field_simp

theorem sum_sampleLaw_occupiedCount (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ p ∈ range (n + 1), (sampleLaw φ θ x n k).real {v | occupiedCount v = p} = 1 := by
  have := isProbabilityMeasure_sampleLaw hφ hφ1 hθ hx hsum hn k
  have h := integral_comp_occupiedCount (φ := φ) (θ := θ) (x := x) (n := n) (k := k)
    (fun _ => (1 : ℝ))
  simp only [one_mul, integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
    ENNReal.toReal_one] at h
  simp only [measureReal_def]
  exact h.symm

-- The probability generating function, Eq. (18).
theorem integral_pow_occupiedCount (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k) (u : ℝ) :
    ∫ v, u ^ occupiedCount v ∂(sampleLaw φ θ x n k) =
      ∑ p ∈ range n, (n.choose p : ℝ) * u ^ (n - p) * (1 - u) ^ p *
        (sigma φ k (((n : ℝ) - p) * θ) / sigma φ k (n * θ)) := by
  have hσ : 0 < sigma φ k (n * θ) := sigma_pos hφ hφ1 k (mul_pos (Nat.cast_pos.mpr hn) hθ)
  have hk' : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [integral_comp_occupiedCount (fun p => u ^ p), sum_mul_sampleLaw_occupiedCount hφ hφ1 hθ hx
    hsum hn k]
  have hbin : ∑ p ∈ range (n + 1), C (u ^ p * n.choose p) * (partitionSeries φ θ - 1) ^ p =
      (C u * partitionSeries φ θ + C (1 - u)) ^ n := by
    rw [show C u * partitionSeries φ θ + C (1 - u) = C u * (partitionSeries φ θ - 1) + 1 by
      rw [map_sub, map_one]; ring, add_pow]
    refine sum_congr rfl fun p _ => ?_
    rw [one_pow, mul_one, mul_pow, map_mul, map_pow, ← map_natCast (C (R := ℝ))]
    ring
  rw [hbin, add_pow, map_sum, mul_sum]
  have hterm : ∀ m ∈ range (n + 1), k.factorial / sigma φ k (n * θ) *
      coeff k ((C u * partitionSeries φ θ) ^ m * C (1 - u) ^ (n - m) * (n.choose m : ℝ⟦X⟧)) =
        (n.choose m : ℝ) * u ^ m * (1 - u) ^ (n - m) * (sigma φ k (m * θ) / sigma φ k (n * θ)) := by
    intro m _
    rw [mul_pow, ← map_pow, ← map_pow, ← map_natCast (C (R := ℝ)), mul_comm (C (u ^ m)),
      mul_assoc, mul_assoc, ← map_mul, ← map_mul, coeff_mul_C, coeff_partitionSeries_pow]
    field_simp
  rw [sum_congr rfl hterm, ← sum_range_reflect, sum_range_succ, Nat.add_sub_cancel,
    Nat.sub_self]
  simp only [Nat.cast_zero, zero_mul, sigma_zero_right φ hk, zero_div, mul_zero, add_zero]
  refine sum_congr rfl fun p hp => ?_
  have hpn : p ≤ n := (mem_range.mp hp).le
  rw [Nat.choose_symm hpn, Nat.sub_sub_self hpn, Nat.cast_sub hpn]

-- The mean of the number of occupied boxes.
theorem integral_occupiedCount (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∫ v, (occupiedCount v : ℝ) ∂(sampleLaw φ θ x n k) =
      n * (1 - sigma φ k (((n : ℝ) - 1) * θ) / sigma φ k (n * θ)) := by
  have hσ : 0 < sigma φ k (n * θ) := sigma_pos hφ hφ1 k (mul_pos (Nat.cast_pos.mpr hn) hθ)
  have hk' : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [integral_comp_occupiedCount (fun p => (p : ℝ)), sum_mul_sampleLaw_occupiedCount hφ hφ1 hθ
    hx hsum hn k]
  have hs : ∑ p ∈ range (n + 1), C ((p : ℝ) * n.choose p) * (partitionSeries φ θ - 1) ^ p =
      n * ((partitionSeries φ θ) ^ n - (partitionSeries φ θ) ^ (n - 1)) := by
    rw [show ∑ p ∈ range (n + 1), C ((p : ℝ) * n.choose p) * (partitionSeries φ θ - 1) ^ p =
        ∑ p ∈ range (n + 1), (p : ℝ⟦X⟧) * n.choose p * (partitionSeries φ θ - 1) ^ p from
      sum_congr rfl fun p _ => by rw [map_mul, map_natCast, map_natCast],
      sum_mul_choose_mul_pow, add_sub_cancel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [hs, ← map_natCast (C (R := ℝ)), coeff_C_mul, map_sub, coeff_partitionSeries_pow,
    coeff_partitionSeries_pow, Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
  field_simp

-- The second factorial moment of the number of occupied boxes.
theorem integral_occupiedCount_mul_sub_one (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∫ v, (occupiedCount v : ℝ) * ((occupiedCount v : ℝ) - 1) ∂(sampleLaw φ θ x n k) =
      n * ((n : ℝ) - 1) * (1 - 2 * (sigma φ k (((n : ℝ) - 1) * θ) / sigma φ k (n * θ)) +
        sigma φ k (((n : ℝ) - 2) * θ) / sigma φ k (n * θ)) := by
  have hσ : 0 < sigma φ k (n * θ) := sigma_pos hφ hφ1 k (mul_pos (Nat.cast_pos.mpr hn) hθ)
  have hk' : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [integral_comp_occupiedCount (fun p => (p : ℝ) * ((p : ℝ) - 1)),
    sum_mul_sampleLaw_occupiedCount hφ hφ1 hθ hx hsum hn k]
  rw [show ∑ p ∈ range (n + 1), C ((p : ℝ) * ((p : ℝ) - 1) * n.choose p) *
        (partitionSeries φ θ - 1) ^ p =
      ∑ p ∈ range (n + 1), (p : ℝ⟦X⟧) * ((p : ℝ⟦X⟧) - 1) * n.choose p *
        (partitionSeries φ θ - 1) ^ p from
    sum_congr rfl fun p _ => by rw [map_mul, map_mul, map_sub, map_natCast, map_natCast,
      map_one], sum_mul_sub_one_mul_choose_mul_pow, add_sub_cancel]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have h1 : n = 1 := by omega
    subst h1
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [show m + 2 - 2 = m by omega]
    have e : (((m + 2 : ℕ) : ℝ⟦X⟧) * (((m + 2 : ℕ) : ℝ⟦X⟧) - 1) * (partitionSeries φ θ - 1) ^ 2 *
        partitionSeries φ θ ^ m) = C (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) *
          (partitionSeries φ θ ^ (m + 2) - C 2 * partitionSeries φ θ ^ (m + 1) +
            partitionSeries φ θ ^ m) := by
      rw [map_mul, map_sub, map_natCast, map_one, map_ofNat]
      ring
    rw [e, coeff_C_mul, map_add, map_sub, coeff_C_mul,
      coeff_partitionSeries_pow, coeff_partitionSeries_pow, coeff_partitionSeries_pow,
      show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℝ) - 2 = (m : ℝ) by push_cast; ring]
    field_simp

-- The variance of the number of occupied boxes.
theorem variance_occupiedCount (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    variance (fun v => (occupiedCount v : ℝ)) (sampleLaw φ θ x n k) =
      n * (sigma φ k (((n : ℝ) - 1) * θ) / sigma φ k (n * θ) +
        ((n : ℝ) - 1) * (sigma φ k (((n : ℝ) - 2) * θ) / sigma φ k (n * θ)) -
          n * (sigma φ k (((n : ℝ) - 1) * θ) / sigma φ k (n * θ)) ^ 2) := by
  have hmean := integral_occupiedCount hφ hφ1 hθ hx hsum hn k
  have hmean' := hmean
  rw [integral_comp_occupiedCount (fun p => (p : ℝ))] at hmean'
  have hfact := integral_occupiedCount_mul_sub_one hφ hφ1 hθ hx hsum hn k
  rw [integral_comp_occupiedCount (fun p => (p : ℝ) * ((p : ℝ) - 1))] at hfact
  have hone := sum_sampleLaw_occupiedCount hφ hφ1 hθ hx hsum hn k
  have e : ∀ (c : ℝ) (p : ℕ) (q : ℝ), ((p : ℝ) - c) ^ 2 * q =
      (p : ℝ) * ((p : ℝ) - 1) * q + (1 - 2 * c) * ((p : ℝ) * q) + c ^ 2 * q :=
    fun c p q => by ring
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, hmean,
    integral_comp_occupiedCount (fun p => ((p : ℝ) - _) ^ 2),
    sum_congr rfl fun p _ => e _ p _, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    hone, hfact, hmean']
  ring

end Moments2

section Sufficiency

variable {φ : ℕ → ℝ} {θ x : ℝ}

theorem length_occupied {n : ℕ} (v : Fin n → ℕ) : (occupied v).length = occupiedCount v := by
  induction n with
  | zero => simp [occupied, occupiedCount]
  | succ n ih =>
    rw [← Fin.cons_self_tail v, occupied_cons, occupiedCount_cons]
    split_ifs <;> simp [ih, add_comm]

open Classical in
/-- **Occupancies of the species seen in a Gibbs–Poisson sample.** For natural numbers $n$
and $k$, the law of the list $(v_{i_1}, \dots, v_{i_p})$ of the nonzero entries of the
Gibbs–Poisson $k$-sample $v$, where $i_1 < \dots < i_p$ are the $i$ with $v_i \neq 0$, when the
$k$-sample's law is a probability measure, and the point mass at the empty list otherwise.

Source: introduced here, for the occupancies $(\hat K_{n,k}(1), \dots, \hat K_{n,k}(p))$ of the
occupied boxes of T. Huillet and S. Martínez, *Occupancy distributions arising in sampling
from Gibbs-Poisson abundance models*, J. Stat. Phys. 153 (2013) 763–800, numbering of
arXiv:1307.3000v2 (the version read), Section 2.3, p. 10, Eq. (15), which are labelled there
in an arbitrary way and are stated for Gibbs–Poisson abundances with $\phi_m \ge 0$,
$\phi_1 > 0$, $\theta > 0$ and $0 < x < x_0$ (Sections 2.1–2.3, pp. 3–6). -/
noncomputable def occupiedLaw (φ : ℕ → ℝ) (θ x : ℝ) (n k : ℕ) : PMF (List ℕ) :=
  if h : IsProbabilityMeasure (sampleLaw φ θ x n k) then
    (@Measure.toPMF _ _ _ _ (sampleLaw φ θ x n k) h).map occupied
  else PMF.pure []

-- Eq. (15): the law of the occupancies of the occupied boxes.
theorem occupiedLaw_apply (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ) (hx : 0 < x)
    (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (l : List ℕ) :
    occupiedLaw φ θ x n k l = ENNReal.ofReal (k.factorial / sigma φ k (n * θ) *
      n.choose l.length *
        (if IsComposition k l then (l.map fun b => sigma φ b θ / b.factorial).prod else 0)) := by
  have hσ : 0 < sigma φ k (n * θ) := sigma_pos hφ hφ1 k (mul_pos (Nat.cast_pos.mpr hn) hθ)
  have hnn : ∀ v : Fin n → ℕ, 0 ≤ k.factorial / sigma φ k (n * θ) *
      ∏ i, sigma φ (v i) θ / (v i).factorial := fun v =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hσ.le) (prod_nonneg fun i _ =>
      div_nonneg (sigma_pos hφ hφ1 _ hθ).le (Nat.cast_nonneg _))
  have hprob := isProbabilityMeasure_sampleLaw hφ hφ1 hθ hx hsum hn k
  rw [occupiedLaw, dite_eq_left hprob, PMF.map_apply]
  simp only [Measure.toPMF_apply]
  rw [tsum_eq_sum (s := Finset.Nat.antidiagonalTuple n k) (fun v hv => by
    rw [sampleLaw_singleton_eq_zero hv, ite_self])]
  refine Eq.trans (b := ∑ b ∈ Finset.Nat.antidiagonalTuple n k with occupied b = l,
    sampleLaw φ θ x n k {b}) ?_ ?_
  · rw [Finset.sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : occupied b = l
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  rw [sum_congr rfl (fun v hv => sampleLaw_singleton hφ hφ1 hθ hx hsum hn
    (Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp hv).1)),
    ← ENNReal.ofReal_sum_of_nonneg (fun v _ => hnn v), ← mul_sum,
    sum_occupied_eq (fun j => sigma φ j θ / j.factorial) (by simp [sigma_zero_left]) n k l]
  congr 1
  ring

-- Sufficiency: the number of occupied boxes is a sufficient statistic for `n`.
theorem isSufficientPMF_occupiedLaw (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1) (hθ : 0 < θ)
    (hx : 0 < x) (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)
    (k : ℕ) :
    MathlibExt.Probability.Statistics.Sufficiency.IsSufficientPMF
      (fun n : {n : ℕ // 0 < n} => occupiedLaw φ θ x n k) List.length := by
  refine MathlibExt.Probability.Statistics.Sufficiency.isSufficientPMF_of_factorization
    (fun n p => (k.factorial / sigma φ k (n * θ) * n.1.choose p).toNNReal)
    (fun l => (if IsComposition k l then (l.map fun b => sigma φ b θ / b.factorial).prod
      else 0).toNNReal) fun n l => ?_
  have hσ : 0 < sigma φ k (n * θ) :=
    sigma_pos hφ hφ1 k (mul_pos (Nat.cast_pos.mpr n.2) hθ)
  have hA : 0 ≤ k.factorial / sigma φ k (n * θ) * (n.1.choose l.length : ℝ) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hσ.le) (Nat.cast_nonneg _)
  rw [occupiedLaw_apply hφ hφ1 hθ hx hsum n.2, ENNReal.ofReal_mul hA, ENNReal.coe_mul]
  rfl

end Sufficiency

section Main

variable {φ : ℕ → ℝ} {θ x : ℝ}

theorem sigma_nonneg (hφ : ∀ m, 0 ≤ φ (m + 1)) (k : ℕ) (hθ : 0 ≤ θ) : 0 ≤ sigma φ k θ := by
  rw [sigma_eq_coeff, coeff_partitionSeries]
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun d _ => mul_nonneg
    (div_nonneg (pow_nonneg hθ _) (Nat.cast_nonneg _)) (coeff_weightSeries_pow_nonneg hφ _ _))

-- The partition function: `∑_k σ_k(θ) x^k / k! = e^{θ φ(x)}`.
theorem hasSum_sigma_mul_pow (hφ : ∀ m, 0 ≤ φ (m + 1)) (hθ : 0 ≤ θ) (hx : 0 ≤ x)
    (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial) :
    HasSum (fun k => sigma φ k θ * x ^ k / k.factorial)
      (Real.exp (θ * ∑' m : ℕ, φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)) := by
  have h := tsum_ofReal_gpWeight hφ hθ hx hsum
  have hnn : ∀ k, 0 ≤ gpWeight φ θ x k := fun k =>
    div_nonneg (mul_nonneg (sigma_nonneg hφ k hθ) (pow_nonneg hx _)) (Nat.cast_nonneg _)
  have hs : Summable (gpWeight φ θ x) := by
    have := ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)
    simpa [ENNReal.toReal_ofReal (hnn _)] using this
  have ht : ∑' k, gpWeight φ θ x k = Real.exp (θ * weightFun φ x) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) (Real.exp_pos _).le).mp h
  rw [← weightFun, ← ht]
  exact hs.hasSum

theorem sampleLaw_indep_of_eq_zero {θ x x' : ℝ} (k : ℕ) :
    sampleLaw φ θ x 0 k = sampleLaw φ θ x' 0 k := by
  unfold sampleLaw
  congr 2
  exact Subsingleton.elim _ _

end Main


theorem partialBell_sigma_eq_Icc (φ : ℕ → ℝ) (θ : ℝ) (k p : ℕ) :
    MetaMathlibExt.partialBellPolynomial k p (fun j => sigma φ j θ) =
      ∑ l ∈ Icc p k,
        MetaMathlibExt.partialBellPolynomial k l φ * (Nat.stirlingSecond l p : ℝ) * θ ^ l := by
  rw [partialBell_sigma_eq]
  symm
  apply sum_subset
  · intro l hl
    rw [mem_Icc] at hl
    exact mem_range.mpr (by omega)
  · intro l hl hnot
    rw [mem_Icc] at hnot
    have hlp : l < p := by
      rw [mem_range] at hl
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlp]
    simp

/-- **Distinct species in a Gibbs–Poisson sample: law, moments and sufficiency.**
Let $\phi_1, \phi_2, \dots \ge 0$ with $\phi_1 > 0$, let $\theta > 0$, and let
$x > 0$ be a point where $\phi(x) = \sum_{m \ge 1} \phi_m x^m / m!$ converges. Let
$\sigma_k(\theta) = \sum_{l=0}^{k} B_{k,l}(\phi_\bullet)\theta^l$, where $B_{k,l}$ is the partial
Bell polynomial. For $n$ independent abundances $\xi_1, \dots, \xi_n$ with the Gibbs–Poisson law
$P(\xi = j) \propto \sigma_j(\theta) x^j / j!$, the $k$-sample is $(\xi_1, \dots, \xi_n)$
conditioned on $\xi_1 + \dots + \xi_n = k$, and $P_{n,k}$ is its number of nonzero entries
(occupied boxes). Then:

1. $\sum_{k \ge 0} \sigma_k(\theta) x^k / k! = e^{\theta\phi(x)}$.
2. For every $x' > 0$ where $\phi(x')$ converges, and all $n$ and $k$, the $k$-samples for $x'$
   and for $x$ have the same law.
3. For every $k$, $P_{n,k}$ is a sufficient statistic for $n \ge 1$ in the occupancies of the
   occupied boxes listed in increasing box order: for each $p$, their conditional law given
   $P_{n,k} = p$ is the same for all $n \ge 1$ with $P(P_{n,k} = p) > 0$.

For $n \ge 1$, with $r_i = \sigma_k((n - i)\theta) / \sigma_k(n\theta)$:

4. If $k \ge 1$, then for every real $u$,
   $E[u^{P_{n,k}}] = \sum_{p=0}^{n-1} \binom{n}{p} u^{n-p} (1-u)^p\,
   \sigma_k((n-p)\theta) / \sigma_k(n\theta)$.
5. If $k \ge 1$, then for every $p \ge 0$,
   $P(P_{n,k} = p) = \binom{n}{p} \sum_{q=1}^{p} (-1)^{p-q} \binom{p}{q}\,
   \sigma_k(q\theta) / \sigma_k(n\theta)$.
6. $E[P_{n,k}] = n(1 - r_1)$ and $\mathrm{Var}(P_{n,k}) = n(r_1 + (n-1) r_2 - n r_1^2)$.
7. For every $p \ge 0$, $P(P_{n,k} = p) = n(n-1)\cdots(n-p+1)\,
   B_{k,p}(\sigma_\bullet(\theta)) / \sigma_k(n\theta)$, where
   $B_{k,p}(\sigma_\bullet(\theta))$ is the partial Bell polynomial in
   $\sigma_1(\theta), \sigma_2(\theta), \dots$, and
   $B_{k,p}(\sigma_\bullet(\theta)) = \sum_{l=p}^{k} B_{k,l}(\phi_\bullet) S_{l,p} \theta^l$,
   where $S_{l,p}$ are the Stirling numbers of the second kind.

Source's version: Huillet and Martínez take $0 < x < x_0$, for the radius of convergence
$x_0 > 0$ of $\phi$. They state the mean and the variance for $k \ge n$ (Proposition 1(a)),
the alternating sum for $p \in \{1, \dots, n\}$ when $k \ge n$ and for $p \in \{1, \dots, k\}$
when $k < n$, and the Bell polynomial form of $P(P_{n,k} = p)$ for
$p \in \{1, \dots, n \wedge k\}$.

Source: T. Huillet and S. Martínez, *Occupancy distributions arising in sampling from
Gibbs-Poisson abundance models*, J. Stat. Phys. 153 (2013) 763–800, numbering of
arXiv:1307.3000v2 (the version read): Section 2.1, Eqs. (2) and (5), pp. 3–4 (statement 1);
Section 2.3, p. 7 (statement 2); pp. 10–11 (statement 3); Proposition 1, p. 11 (statements 4
to 6); Eqs. (16) and (17), p. 10, and Corollary 2, p. 12 (statement 7). -/
theorem occupancy_law_and_sufficiency {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ (m + 1)) (hφ1 : 0 < φ 1)
    {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (hsum : Summable fun m : ℕ => φ (m + 1) * x ^ (m + 1) / (m + 1).factorial) :
    HasSum (fun k => sigma φ k θ * x ^ k / k.factorial)
        (Real.exp (θ * ∑' m : ℕ, φ (m + 1) * x ^ (m + 1) / (m + 1).factorial)) ∧
      (∀ x' : ℝ, 0 < x' →
        (Summable fun m : ℕ => φ (m + 1) * x' ^ (m + 1) / (m + 1).factorial) →
          ∀ n k, sampleLaw φ θ x' n k = sampleLaw φ θ x n k) ∧
      (∀ k, MathlibExt.Probability.Statistics.Sufficiency.IsSufficientPMF
        (fun n : {n : ℕ // 0 < n} => occupiedLaw φ θ x n k) List.length) ∧
      ∀ n : ℕ, 0 < n → ∀ k : ℕ,
        (0 < k → ∀ u : ℝ, ∫ v, u ^ occupiedCount v ∂(sampleLaw φ θ x n k) =
          ∑ p ∈ range n, (n.choose p : ℝ) * u ^ (n - p) * (1 - u) ^ p *
            (sigma φ k (((n : ℝ) - p) * θ) / sigma φ k (n * θ))) ∧
        (0 < k → ∀ p : ℕ, (sampleLaw φ θ x n k).real {v | occupiedCount v = p} =
          n.choose p * ∑ q ∈ Icc 1 p,
            (-1) ^ (p - q) * p.choose q * sigma φ k (q * θ) / sigma φ k (n * θ)) ∧
        ∫ v, (occupiedCount v : ℝ) ∂(sampleLaw φ θ x n k) =
          n * (1 - sigma φ k (((n : ℝ) - 1) * θ) / sigma φ k (n * θ)) ∧
        variance (fun v => (occupiedCount v : ℝ)) (sampleLaw φ θ x n k) =
          n * (sigma φ k (((n : ℝ) - 1) * θ) / sigma φ k (n * θ) +
            ((n : ℝ) - 1) * (sigma φ k (((n : ℝ) - 2) * θ) / sigma φ k (n * θ)) -
              n * (sigma φ k (((n : ℝ) - 1) * θ) / sigma φ k (n * θ)) ^ 2) ∧
        ∀ p : ℕ, (sampleLaw φ θ x n k).real {v | occupiedCount v = p} =
            n.descFactorial p *
              MetaMathlibExt.partialBellPolynomial k p (fun j => sigma φ j θ) /
                sigma φ k (n * θ) ∧
          MetaMathlibExt.partialBellPolynomial k p (fun j => sigma φ j θ) =
            ∑ l ∈ Icc p k,
              MetaMathlibExt.partialBellPolynomial k l φ * (Nat.stirlingSecond l p : ℝ) *
                θ ^ l := by
  refine ⟨hasSum_sigma_mul_pow hφ hθ.le hx.le hsum, fun x' hx' hsum' n k => ?_,
    fun k => isSufficientPMF_occupiedLaw hφ hφ1 hθ hx hsum k, fun n hn k =>
      ⟨fun hk u => integral_pow_occupiedCount hφ hφ1 hθ hx hsum hn hk u,
        fun hk p => sampleLaw_occupiedCount_eq_sum hφ hφ1 hθ hx hsum hn hk p,
        integral_occupiedCount hφ hφ1 hθ hx hsum hn k,
        variance_occupiedCount hφ hφ1 hθ hx hsum hn k,
        fun p => ⟨sampleLaw_occupiedCount_eq_bell hφ hφ1 hθ hx hsum hn k p,
          partialBell_sigma_eq_Icc φ θ k p⟩⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact sampleLaw_indep_of_eq_zero k
  · exact sampleLaw_indep hφ hφ1 hθ hx' hx hsum' hsum hn k

end

end Domains.Biology.PopulationGenetics.GibbsPoisson
