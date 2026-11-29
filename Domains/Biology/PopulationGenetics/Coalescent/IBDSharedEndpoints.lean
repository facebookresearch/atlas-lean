/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import MathlibExt.Data.Nat.Choose.DescFactorialSum
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.GammaSum

/-!
# Shared recombination endpoints in coalescent IBD simulation

Temple, Browning and Thompson (2025) simulate the segments of genome that sampled haplotypes
share identical by descent (IBD) around a focal position, on a Kingman coalescent tree. They
justify the two shortcuts of their algorithm, pruning short segments and merging haplotypes that
share their recombination endpoints, by four results, which this file proves.

* **Segment lengths** (their Eqs. (6) and (7)). In each meiosis the crossovers form a Poisson
  process of rate one per Morgan along the chromosome, so the first crossover on either side of
  the focal position is at an exponential distance of rate one, and the two sides and the meioses
  are independent. A lineage that descends from an ancestor `m = N t` generations ago has gone
  through `m` meioses, so the distance `R` to the first crossover on its right, the minimum over
  the meioses, is exponential with rate `N t`, and the length `W = L + R` of the segment around
  the focal position has the gamma law of shape `2` and rate `N t`:
  `P(R > w) = e^{-N t w}` and `P(W > w) = e^{-N t w} (1 + N t w)` for `w ≥ 0`.
* **Coalescent times** (Eq. (8)). With `n` sampled haploids, the expected time until only
  `k - 1` lineages remain is `E[T⁺_{n:k}] = ∑_{l=k}^{n} (l.choose 2)⁻¹ = 2 (1/(k - 1) - 1/n)`.
* **Merging of endpoints** (Proposition 1). If haplotypes `a, b` coalesce into `c` at time `u`
  and `c` coalesces further into `e` at time `u + v`, the right endpoints accumulated on the
  branches are independent, `R_{a,c}, R_{b,c} ∼ Exp(u)` and `R_{c,e} ∼ Exp(v)`, and `a` and `b`
  carry the same endpoint above `c` with probability `v / (2 u + v)`. With `u / 2` and
  `u / 2 + v / 2` the expected times `E[T⁺_{n:(k+1)}]` and `E[T⁺_{n:(j+1)}]`, `j < k ≤ n`, this
  is `(k - j) n / (n k + n j - 2 k j)`, which is `1` at `j = 1`, `k = n` and tends to `1` when
  `j / k → 0`. At `k = n` the branches below `c` have length `u = 0` and carry no crossover
  (an endpoint at distance `∞`), and the shared branch has the first crossover with probability
  `1`.
* **Cost of deep coalescences** (Theorem 1). If `B₀ = n` and, given `B_{j-1}`, `B_j` is binomial
  with `B_{j-1}` trials and success probability `1/2` (the size of one of the two subtrees of a
  random halving), then `E[B_j (B_{j-1} - B_j)] = n (n - 1) 2^{-2j}`, and for a bounded depth
  `j ≥ 1`, fixed or varying with `n` below a fixed bound, this mean plus `c n` times the standard
  deviation, for any sequence `c = O(1)`, divided by `n² 2^{-2j}`, tends to `1` as `n → ∞`: the
  standard deviation is `O(n^{3/2})`.

Time is measured in units of `N` generations for a population of `N` haploids. This is the time
scale of `KingmanTimes`: `M` generations for `M` gene copies, where `M = 2N'` for `N'` diploid
individuals and `M = N` here. The binomial step is written through its probability mass function
`C(m, k) 2^{-m}`.

## Main results

* `shared_recombination_endpoints`: the four results together.

## References

* S. D. Temple, S. R. Browning and E. A. Thompson, *Fast simulation of identity-by-descent
  segments*, Bull. Math. Biol. 87 (2025), no. 7, article 84, Sections 2.2, 5, 6 and 7:
  Eqs. (6)–(8), Proposition 1, Theorem 1 with Eqs. (9)–(12),
  https://doi.org/10.1007/s11538-025-01464-8.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset Asymptotics
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.IBDSharedEndpoints

universe u

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Segment lengths -/

-- The upper tail of the exponential law of rate `r > 0`: `P(X > w) = e^{-r w}` for `w ≥ 0`.
private lemma expMeasure_real_Ioi {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) :
    (expMeasure r).real (Set.Ioi w) = Real.exp (-(r * w)) := by
  simpa [expMeasure] using gammaMeasure_real_Ioi_natCast_add_one 0 hr hw

-- The infimum of a nonempty finite family is its `Finset.inf'`.
private lemma iInf_eq_inf' {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ⨅ i, f i = univ.inf' univ_nonempty f :=
  le_antisymm (le_inf' _ _ fun i _ => ciInf_le (Set.finite_range f).bddBelow i)
    (le_ciInf fun i => inf'_le _ (mem_univ i))

-- The first of `m ≥ 1` independent rate-one exponential clocks rings at an exponential time of
-- rate `m`.
private lemma hasLaw_iInf [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {D : Fin m → Ω → ℝ}
    (hDm : ∀ i, Measurable (D i)) (hD : ∀ i, HasLaw (D i) (expMeasure 1) μ)
    (hind : iIndepFun D μ) : HasLaw (fun ω => ⨅ i, D i ω) (expMeasure m) μ := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨-, -, -, hT, -⟩ :=
    competing_exponential_clocks (fun _ => (1 : ℝ)) (fun _ => one_pos) hDm hD hind
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hT
  convert hT using 1
  funext ω
  exact iInf_eq_inf' _

-- The minima over two disjoint parts of an independent family are independent.
private lemma indepFun_iInf {m : ℕ} {D E : Fin m → Ω → ℝ} (hDm : ∀ i, Measurable (D i))
    (hEm : ∀ i, Measurable (E i)) (hind : iIndepFun (Sum.elim D E) μ) :
    IndepFun (fun ω => ⨅ i, E i ω) (fun ω => ⨅ i, D i ω) μ := by
  have hmeas : ∀ i, Measurable (Sum.elim D E i) := by
    rintro (i | i)
    exacts [hDm i, hEm i]
  have h := hind.indepFun_set (Set.range Sum.inr) (Set.range Sum.inl)
    Set.isCompl_range_inl_range_inr.disjoint.symm hmeas
  exact h.comp (φ := fun g => ⨅ i, g ⟨Sum.inr i, Set.mem_range_self i⟩)
    (ψ := fun g => ⨅ i, g ⟨Sum.inl i, Set.mem_range_self i⟩)
    (Measurable.iInf fun i => measurable_pi_apply _)
    (Measurable.iInf fun i => measurable_pi_apply _)

-- Eqs. (6) and (7), for `m ≥ 1` meioses.
private lemma segment_lengths [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {D E : Fin m → Ω → ℝ} (hDm : ∀ i, Measurable (D i)) (hEm : ∀ i, Measurable (E i))
    (hD : ∀ i, HasLaw (D i) (expMeasure 1) μ) (hE : ∀ i, HasLaw (E i) (expMeasure 1) μ)
    (hind : iIndepFun (Sum.elim D E) μ) {w : ℝ} (hw : 0 ≤ w) :
    μ.real {ω | w < ⨅ i, D i ω} = Real.exp (-(m * w)) ∧
      μ.real {ω | w < (⨅ i, E i ω) + ⨅ i, D i ω} = Real.exp (-(m * w)) * (1 + m * w) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hDind := hind.precomp (g := Sum.inl) Sum.inl_injective
  have hEind := hind.precomp (g := Sum.inr) Sum.inr_injective
  have hR := hasLaw_iInf hm hDm hD hDind
  have hL := hasLaw_iInf hm hEm hE hEind
  have hW := (indepFun_iInf hDm hEm hind).hasLaw_add_gammaMeasure one_pos one_pos hm' hL hR
  constructor
  · rw [hR.measureReal_eq (p := fun x => w < x) measurableSet_Ioi]
    exact expMeasure_real_Ioi hm' hw
  · rw [show {ω | w < (⨅ i, E i ω) + ⨅ i, D i ω} =
        {ω | w < ((fun ω => ⨅ i, E i ω) + fun ω => ⨅ i, D i ω) ω} from rfl,
      hW.measureReal_eq (p := fun x => w < x) measurableSet_Ioi]
    have h := gammaMeasure_real_Ioi_natCast_add_one 1 hm' hw
    norm_num [sum_range_succ] at h
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact h

/-! ### Coalescent times -/

-- `∑_{l=a}^{n} (l.choose 2)⁻¹ = 2 (1/(a - 1) - 1/n)` for `2 ≤ a ≤ n + 1`.
private lemma sum_Icc_inv_choose_two {a n : ℕ} (ha : 2 ≤ a) (han : a ≤ n + 1) :
    ∑ l ∈ Icc a n, ((l.choose 2 : ℕ) : ℝ)⁻¹ = 2 * (1 / ((a : ℝ) - 1) - 1 / n) := by
  have h1 := sum_inv_choose_two (n := n) (by omega)
  have h2 := sum_inv_choose_two (n := a - 1) (by omega)
  have hsplit : ∑ l ∈ Icc 2 (a - 1), ((l.choose 2 : ℕ) : ℝ)⁻¹ +
      ∑ l ∈ Icc a n, ((l.choose 2 : ℕ) : ℝ)⁻¹ = ∑ l ∈ Icc 2 n, ((l.choose 2 : ℕ) : ℝ)⁻¹ := by
    rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc,
      Nat.sub_add_cancel (by omega : 1 ≤ a)]
    exact sum_Ico_consecutive _ ha han
  rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at h2
  linarith

-- The expected time `E[∑_{l=a}^{n} T l]`, for `a ≥ 2`.
private lemma integral_sum_Icc {n a : ℕ} (K : KingmanTimes μ n) (ha : 2 ≤ a) :
    ∫ ω, ∑ l ∈ Icc a n, K.T l ω ∂μ = ∑ l ∈ Icc a n, ((l.choose 2 : ℕ) : ℝ)⁻¹ := by
  have hsub : ∀ l ∈ Icc a n, l ∈ Icc 2 n := fun l hl => by
    rw [mem_Icc] at hl ⊢
    omega
  rw [integral_finsetSum _ fun l hl => K.integrable_T (hsub l hl)]
  exact sum_congr rfl fun l hl => K.integral_T (hsub l hl)

/-! ### Merging of endpoints -/

-- Proposition 1, first part: the shared branch has the first of three independent exponential
-- endpoints with probability `v / (2 u + v)`.
private lemma measureReal_min_eq [IsProbabilityMeasure μ] {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {X Y Z : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z)
    (hX : HasLaw X (expMeasure u) μ) (hY : HasLaw Y (expMeasure u) μ)
    (hZ : HasLaw Z (expMeasure v) μ) (hind : iIndepFun ![X, Y, Z] μ) :
    μ.real {ω | min (min (X ω) (Y ω)) (Z ω) = Z ω} = v / (2 * u + v) := by
  have hq : ∀ i, 0 < (![u, u, v] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [hu, hv]
  have hmeas : ∀ i, Measurable ((![X, Y, Z] : Fin 3 → Ω → ℝ) i) := by
    intro i
    fin_cases i <;> simpa
  have hlaw : ∀ i, HasLaw ((![X, Y, Z] : Fin 3 → Ω → ℝ) i)
      (expMeasure ((![u, u, v] : Fin 3 → ℝ) i)) μ := by
    intro i
    fin_cases i <;> simpa
  obtain ⟨J, -, hae, -, -, hJ, -⟩ := competing_exponential_clocks _ hq hmeas hlaw hind
  have hset : {ω | min (min (X ω) (Y ω)) (Z ω) = Z ω} =ᵐ[μ] J ⁻¹' {2} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae] with ω hω
    obtain ⟨hT, hlt⟩ := hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    generalize J ω = j at hT hlt
    generalize (univ.inf' univ_nonempty fun i => (![X, Y, Z] : Fin 3 → Ω → ℝ) i ω) = t at hT hlt
    fin_cases j
    · have h2 := hlt 2 (by decide)
      norm_num at hT h2 ⊢
      intro h
      have : min (min (X ω) (Y ω)) (Z ω) ≤ X ω := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · have h2 := hlt 2 (by decide)
      norm_num at hT h2 ⊢
      intro h
      have : min (min (X ω) (Y ω)) (Z ω) ≤ Y ω := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · have h0 := hlt 0 (by decide)
      have h1 := hlt 1 (by decide)
      norm_num at hT h0 h1 ⊢
      exact ⟨by linarith, by linarith⟩
  rw [measureReal_congr hset, hJ 2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring_nf

-- `1/x + 1/y - 2/z > 0` for `0 < x < y ≤ z`.
private lemma inv_add_inv_sub_pos {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y ≤ z) :
    0 < 1 / x + 1 / y - 2 / z := by
  have h1 : 1 / z ≤ 1 / y := one_div_le_one_div_of_le (hx.trans hxy) hyz
  have h2 : 1 / z < 1 / x := one_div_lt_one_div_of_lt hx (hxy.trans_le hyz)
  have : 2 / z = 1 / z + 1 / z := by ring
  linarith

-- Proposition 1, second part: the probability at twice the expected coalescent times.
private lemma merge_ratio {n : ℕ} (K : KingmanTimes μ n) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hkn : k ≤ n) {u v : ℝ} (hu : u / 2 = ∫ ω, ∑ l ∈ Icc (k + 1) n, K.T l ω ∂μ)
    (hv : v / 2 = ∫ ω, ∑ l ∈ Icc (j + 1) n, K.T l ω ∂μ -
      ∫ ω, ∑ l ∈ Icc (k + 1) n, K.T l ω ∂μ) :
    v / (2 * u + v) = (1 - j / k) / (1 + j / k - 2 * j / n) ∧
      v / (2 * u + v) = (k - j) * n / (n * k + n * j - 2 * k * j) ∧
      (k = n → u = 0) ∧ (j = 1 → k = n → v / (2 * u + v) = 1) := by
  rw [integral_sum_Icc K (by omega), sum_Icc_inv_choose_two (by omega) (by omega)] at hu
  rw [integral_sum_Icc K (by omega), sum_Icc_inv_choose_two (by omega) (by omega),
    integral_sum_Icc K (by omega), sum_Icc_inv_choose_two (by omega) (by omega)] at hv
  push_cast at hu hv
  simp only [add_sub_cancel_right] at hu hv
  have hx : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hxy : (j : ℝ) < k := by exact_mod_cast hjk
  have hyz : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hx0 : (0 : ℝ) < j := by linarith
  have hy0 : (0 : ℝ) < k := by linarith
  have hz0 : (0 : ℝ) < n := by linarith
  have hpos := inv_add_inv_sub_pos hx0 hxy hyz
  have hu' : u = 4 * (1 / k - 1 / n) := by linarith
  have hv' : v = 4 * (1 / j - 1 / k) := by linarith
  have hD1 : 2 * u + v = 4 * (1 / j + 1 / k - 2 / n) := by rw [hu', hv']; ring
  have hD2 : (1 : ℝ) + j / k - 2 * j / n = j * (1 / j + 1 / k - 2 / n) := by
    field_simp
  have hD3 : (n : ℝ) * k + n * j - 2 * k * j = j * k * n * (1 / j + 1 / k - 2 / n) := by
    field_simp
  have hne1 : (1 : ℝ) / j + 1 / k - 2 / n ≠ 0 := hpos.ne'
  have hne2 : (1 : ℝ) + j / k - 2 * j / n ≠ 0 := by rw [hD2]; positivity
  have hne3 : (n : ℝ) * k + n * j - 2 * k * j ≠ 0 := by rw [hD3]; positivity
  have e1 : v / (2 * u + v) = (1 / j - 1 / k) / (1 / j + 1 / k - 2 / n) := by
    rw [hD1, hv', mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  refine ⟨?_, ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [e1, div_eq_div_iff hne1 hne2]
    field_simp
  · rw [e1, div_eq_div_iff hne1 hne3]
    field_simp
  · rw [hu', h]
    ring
  · subst h1 h2
    rw [e1]
    have hn1 : (1 : ℝ) < k := by exact_mod_cast hjk
    have hne : (1 : ℝ) / 1 - 1 / k ≠ 0 := by
      have : (1 : ℝ) / k < 1 := (div_lt_one hy0).2 hn1
      norm_num at this ⊢
      linarith
    push_cast
    rw [show (1 : ℝ) / 1 + 1 / k - 2 / k = 1 / 1 - 1 / k by ring, div_self hne]

-- Proposition 1, the limit: the probability tends to `1` when `j / k → 0`.
private lemma tendsto_merge_ratio {ι : Type*} {l : Filter ι} {j k n : ι → ℕ}
    (h : ∀ i, 1 ≤ j i ∧ j i < k i ∧ k i ≤ n i)
    (hjk : Tendsto (fun i => (j i : ℝ) / k i) l (𝓝 0)) :
    Tendsto (fun i => ((k i : ℝ) - j i) * n i / (n i * k i + n i * j i - 2 * k i * j i)) l
      (𝓝 1) := by
  have hjn : Tendsto (fun i => (j i : ℝ) / n i) l (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hjk
    obtain ⟨h1, h2, h3⟩ := h i
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < k i))
      (by exact_mod_cast h3)
  have hlim : Tendsto (fun i => (1 - (j i : ℝ) / k i) / (1 + j i / k i - 2 * (j i / n i))) l
      (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hjk).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add hjk).sub (hjn.const_mul 2))
      (by norm_num : (1 : ℝ) + 0 - 2 * 0 ≠ 0)
    rw [show ((1 : ℝ) - 0) / (1 + 0 - 2 * 0) = 1 by norm_num] at this
    exact this
  refine hlim.congr fun i => ?_
  obtain ⟨h1, h2, h3⟩ := h i
  have hx : (1 : ℝ) ≤ j i := by exact_mod_cast h1
  have hxy : (j i : ℝ) < k i := by exact_mod_cast h2
  have hyz : (k i : ℝ) ≤ n i := by exact_mod_cast h3
  have hx0 : (0 : ℝ) < j i := by linarith
  have hy0 : (0 : ℝ) < k i := by linarith
  have hz0 : (0 : ℝ) < n i := by linarith
  have hpos := inv_add_inv_sub_pos hx0 hxy hyz
  have hD : (1 : ℝ) + j i / k i - 2 * (j i / n i) = j i * (1 / j i + 1 / k i - 2 / n i) := by
    field_simp
  have hD' : (n i : ℝ) * k i + n i * j i - 2 * k i * j i =
      j i * k i * n i * (1 / j i + 1 / k i - 2 / n i) := by
    field_simp
  have hne1 : (1 : ℝ) + j i / k i - 2 * (j i / n i) ≠ 0 := by rw [hD]; positivity
  have hne2 : (n i : ℝ) * k i + n i * j i - 2 * k i * j i ≠ 0 := by rw [hD']; positivity
  rw [div_eq_div_iff hne1 hne2]
  field_simp

/-! ### Cost of deep coalescences -/

section Halving

variable [IsProbabilityMeasure μ] {n : ℕ} {B : ℕ → Ω → ℕ}

-- Under the binomial step, the subtree sizes do not increase.
private lemma ae_succ_le
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) :
    ∀ᵐ ω ∂μ, B (i + 1) ω ≤ B i ω := by
  have hnull : ∀ m k, m < k → μ {ω | B i ω = m ∧ B (i + 1) ω = k} = 0 := by
    intro m k hmk
    have h := hstep i m k
    rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, zero_div, mul_zero] at h
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 h
  have hcover : {ω | ¬ B (i + 1) ω ≤ B i ω} ⊆
      ⋃ m, ⋃ k, ⋃ (_ : m < k), {ω | B i ω = m ∧ B (i + 1) ω = k} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨_, _, hω, rfl, rfl⟩
  rw [ae_iff]
  refine measure_mono_null hcover ?_
  simp only [measure_iUnion_null_iff]
  exact fun m k hmk => hnull m k hmk

-- Every subtree size is at most `n`.
private lemma ae_le (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) :
    ∀ i, ∀ᵐ ω ∂μ, B i ω ≤ n
  | 0 => h0.mono fun _ h => h.le
  | i + 1 => (ae_succ_le hstep i).mp ((ae_le h0 hstep i).mono fun _ h1 h2 => h2.trans h1)

-- The expectation of a function of two consecutive sizes, as a finite sum.
private lemma integral_pair (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) (h : ℕ → ℕ → ℝ) :
    ∫ ω, h (B i ω) (B (i + 1) ω) ∂μ = ∑ m ∈ range (n + 1),
      μ.real {ω | B i ω = m} * ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * h m k := by
  have hmeas : ∀ m k, MeasurableSet {ω | B i ω = m ∧ B (i + 1) ω = k} := fun m k =>
    (hB i (measurableSet_singleton m)).inter (hB (i + 1) (measurableSet_singleton k))
  have hae : (fun ω => h (B i ω) (B (i + 1) ω)) =ᵐ[μ] fun ω => ∑ m ∈ range (n + 1),
      ∑ k ∈ range (n + 1), Set.indicator {ω | B i ω = m ∧ B (i + 1) ω = k} (fun _ => h m k) ω := by
    filter_upwards [ae_le h0 hstep i, ae_le h0 hstep (i + 1)] with ω h1 h2
    rw [sum_eq_single (B i ω), sum_eq_single (B (i + 1) ω)]
    · simp [Set.indicator]
    · intro k _ hk
      simp [Set.indicator, Ne.symm hk]
    · intro hk
      simp only [mem_range, not_lt] at hk
      omega
    · intro m _ hm
      refine sum_eq_zero fun k _ => ?_
      simp [Set.indicator, Ne.symm hm]
    · intro hm
      simp only [mem_range, not_lt] at hm
      omega
  rw [integral_congr_ae hae, integral_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun k _ => (integrable_const _).indicator (hmeas m k)]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_const _).indicator (hmeas m k)]
  simp_rw [integral_indicator_const _ (hmeas m _), hstep, smul_eq_mul]
  have hm' : m ≤ n := by
    rw [mem_range] at hm
    omega
  have hsub : ∑ k ∈ range (n + 1), (m.choose k : ℝ) / 2 ^ m * h m k =
      ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * h m k := by
    symm
    refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [← hsub, mul_sum]
  exact sum_congr rfl fun k _ => by ring

-- The expectation of a function of one size, as a finite sum.
private lemma integral_single (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) (g : ℕ → ℝ) :
    ∫ ω, g (B i ω) ∂μ = ∑ m ∈ range (n + 1), μ.real {ω | B i ω = m} * g m := by
  rw [integral_pair hB h0 hstep i (fun m _ => g m)]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_mul, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity), one_mul]

-- The tower property for one binomial step.
private lemma integral_pair_eq (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) (h : ℕ → ℕ → ℝ) :
    ∫ ω, h (B i ω) (B (i + 1) ω) ∂μ = ∫ ω, ∑ k ∈ range (B i ω + 1),
      ((B i ω).choose k : ℝ) / 2 ^ (B i ω) * h (B i ω) k ∂μ := by
  rw [integral_pair hB h0 hstep i h,
    integral_single hB h0 hstep i (fun m => ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * h m k)]

-- Functions of one size are integrable.
private lemma integrable_single (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) (g : ℕ → ℝ) :
    Integrable (fun ω => g (B i ω)) μ := by
  refine Integrable.of_bound (Measurable.of_discrete.comp (hB i)).aestronglyMeasurable
    (∑ m ∈ range (n + 1), ‖g m‖) ?_
  filter_upwards [ae_le h0 hstep i] with ω hω
  exact single_le_sum (f := fun m => ‖g m‖) (fun _ _ => norm_nonneg _)
    (mem_range.2 (by omega))

-- `(a)_{r+1} = (a)_r (a - r)` in `ℝ`.
private lemma cast_descFactorial_succ (a r : ℕ) :
    (a.descFactorial (r + 1) : ℝ) = a.descFactorial r * ((a : ℝ) - r) := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt r a with h | h
  · rw [Nat.cast_mul, Nat.cast_sub h]
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
    simp

-- The falling factorials up to order four, as polynomials.
private lemma cast_descFactorial_le_four (a : ℕ) :
    (a.descFactorial 1 : ℝ) = a ∧ (a.descFactorial 2 : ℝ) = a * (a - 1) ∧
      (a.descFactorial 3 : ℝ) = a * (a - 1) * (a - 2) ∧
      (a.descFactorial 4 : ℝ) = a * (a - 1) * (a - 2) * (a - 3) := by
  have h1 := cast_descFactorial_succ a 0
  have h2 := cast_descFactorial_succ a 1
  have h3 := cast_descFactorial_succ a 2
  have h4 := cast_descFactorial_succ a 3
  simp only [Nat.descFactorial_zero, Nat.cast_one, CharP.cast_eq_zero, sub_zero, one_mul,
    zero_add, Nat.reduceAdd, Nat.cast_ofNat] at h1 h2 h3 h4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2, h1]
  · rw [h3, h2, h1]
  · rw [h4, h3, h2, h1]

-- The factorial moments of one binomial step with success probability `1/2`.
private lemma sum_choose_mul_descFactorial (m r : ℕ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial r =
      (m.descFactorial r : ℝ) / 2 ^ r := by
  have h : ∑ k ∈ range (m + 1), (m.choose k : ℝ) * k.descFactorial r =
      m.descFactorial r * 2 ^ (m - r) := by
    exact_mod_cast Nat.sum_range_choose_mul_descFactorial m r
  have h' : ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial r =
      (m.descFactorial r * 2 ^ (m - r)) / 2 ^ m := by
    rw [← h, sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [h']
  rcases lt_or_ge m r with hmr | hrm
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hmr]
    simp
  · rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hrm]

-- The factorial moments of the sizes: `E[(B i)_r] = (n)_r 2^{-r i}`.
private lemma integral_descFactorial (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (r : ℕ) :
    ∀ i, ∫ ω, ((B i ω).descFactorial r : ℝ) ∂μ = (n.descFactorial r : ℝ) / 2 ^ (r * i)
  | 0 => by
    rw [integral_congr_ae (h0.mono fun ω h => by simp [h] :
      (fun ω => ((B 0 ω).descFactorial r : ℝ)) =ᵐ[μ] fun _ => (n.descFactorial r : ℝ))]
    simp
  | i + 1 => by
    have h := integral_pair_eq hB h0 hstep i (fun _ k => (k.descFactorial r : ℝ))
    simp only [sum_choose_mul_descFactorial] at h
    rw [h, integral_div, integral_descFactorial hB h0 hstep r i, mul_add, mul_one, pow_add,
      div_div]

-- One step of the comparisons `k (m - k)`: `E = m (m - 1) / 4`.
private lemma sum_choose_mul_comparisons (m : ℕ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * ((k : ℝ) * ((m : ℝ) - k)) =
      (m.descFactorial 2 : ℝ) / 4 := by
  have h1 := sum_choose_mul_descFactorial m 1
  have h2 := sum_choose_mul_descFactorial m 2
  have e : ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * ((k : ℝ) * ((m : ℝ) - k)) =
      ((m : ℝ) - 1) * ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial 1 -
        ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    obtain ⟨d1, d2, -, -⟩ := cast_descFactorial_le_four k
    rw [d1, d2]
    ring
  rw [e, h1, h2]
  obtain ⟨d1, d2, -, -⟩ := cast_descFactorial_le_four m
  rw [d1, d2]
  ring

-- One step of the squared comparisons: `E = (m)_4 / 16 + (m)_3 / 4 + (m)_2 / 4`.
private lemma sum_choose_mul_comparisons_sq (m : ℕ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * ((k : ℝ) * ((m : ℝ) - k)) ^ 2 =
      (m.descFactorial 4 : ℝ) / 16 + (m.descFactorial 3 : ℝ) / 4 + (m.descFactorial 2 : ℝ) / 4 := by
  have e : ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * ((k : ℝ) * ((m : ℝ) - k)) ^ 2 =
      ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial 4 +
        (6 - 2 * (m : ℝ)) * ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial 3 +
        ((m : ℝ) ^ 2 - 6 * m + 7) *
          ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial 2 +
        ((m : ℝ) - 1) ^ 2 * ∑ k ∈ range (m + 1), (m.choose k : ℝ) / 2 ^ m * k.descFactorial 1 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    obtain ⟨d1, d2, d3, d4⟩ := cast_descFactorial_le_four k
    rw [d1, d2, d3, d4]
    ring
  rw [e, sum_choose_mul_descFactorial, sum_choose_mul_descFactorial, sum_choose_mul_descFactorial,
    sum_choose_mul_descFactorial]
  obtain ⟨d1, d2, d3, d4⟩ := cast_descFactorial_le_four m
  rw [d1, d2, d3, d4]
  ring

-- Eq. (12): `E[B_{i+1} (B_i - B_{i+1})] = n (n - 1) 2^{-2(i+1)}`.
private lemma integral_comparisons (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) :
    ∫ ω, (B (i + 1) ω : ℝ) * ((B i ω : ℝ) - B (i + 1) ω) ∂μ =
      n * (n - 1) / 2 ^ (2 * (i + 1)) := by
  have h := integral_pair_eq hB h0 hstep i (fun m k => (k : ℝ) * ((m : ℝ) - k))
  simp only [sum_choose_mul_comparisons] at h
  rw [h, integral_div, integral_descFactorial hB h0 hstep 2 i,
    (cast_descFactorial_le_four n).2.1, mul_add, mul_one, pow_add]
  ring

-- The second moment `E[(B_{i+1} (B_i - B_{i+1}))²]`.
private lemma integral_comparisons_sq (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) :
    ∫ ω, ((B (i + 1) ω : ℝ) * ((B i ω : ℝ) - B (i + 1) ω)) ^ 2 ∂μ =
      (n.descFactorial 4 : ℝ) / 2 ^ (4 * (i + 1)) +
        2 * (n.descFactorial 3 : ℝ) / 2 ^ (3 * (i + 1)) +
        (n.descFactorial 2 : ℝ) / 2 ^ (2 * (i + 1)) := by
  have h := integral_pair_eq hB h0 hstep i (fun m k => ((k : ℝ) * ((m : ℝ) - k)) ^ 2)
  simp only [sum_choose_mul_comparisons_sq] at h
  have hI4 : Integrable (fun ω => ((B i ω).descFactorial 4 : ℝ) / 16) μ :=
    integrable_single hB h0 hstep i (fun m => (m.descFactorial 4 : ℝ) / 16)
  have hI3 : Integrable (fun ω => ((B i ω).descFactorial 3 : ℝ) / 4) μ :=
    integrable_single hB h0 hstep i (fun m => (m.descFactorial 3 : ℝ) / 4)
  have hI2 : Integrable (fun ω => ((B i ω).descFactorial 2 : ℝ) / 4) μ :=
    integrable_single hB h0 hstep i (fun m => (m.descFactorial 2 : ℝ) / 4)
  have hI43 : Integrable (fun ω => ((B i ω).descFactorial 4 : ℝ) / 16 +
      ((B i ω).descFactorial 3 : ℝ) / 4) μ := hI4.add hI3
  rw [h, integral_add hI43 hI2, integral_add hI4 hI3,
    integral_div, integral_div, integral_div, integral_descFactorial hB h0 hstep 4 i,
    integral_descFactorial hB h0 hstep 3 i, integral_descFactorial hB h0 hstep 2 i]
  simp only [mul_add, mul_one, pow_add]
  ring

-- The variance of `B_{i+1} (B_i - B_{i+1})`.
private lemma variance_comparisons (hB : ∀ i, Measurable (B i)) (h0 : ∀ᵐ ω ∂μ, B 0 ω = n)
    (hstep : ∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
      μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) (i : ℕ) :
    Var[fun ω => (B (i + 1) ω : ℝ) * ((B i ω : ℝ) - B (i + 1) ω); μ] =
      (n.descFactorial 4 : ℝ) / 2 ^ (4 * (i + 1)) +
        2 * (n.descFactorial 3 : ℝ) / 2 ^ (3 * (i + 1)) +
        (n.descFactorial 2 : ℝ) / 2 ^ (2 * (i + 1)) - (n * (n - 1) / 2 ^ (2 * (i + 1))) ^ 2 := by
  have hm : Measurable fun ω => (B (i + 1) ω : ℝ) * ((B i ω : ℝ) - B (i + 1) ω) :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ => (p.2 : ℝ) * ((p.1 : ℝ) - p.2))).comp
      ((hB i).prodMk (hB (i + 1)))
  have hmem : MemLp (fun ω => (B (i + 1) ω : ℝ) * ((B i ω : ℝ) - B (i + 1) ω)) 2 μ := by
    refine MemLp.of_bound hm.aestronglyMeasurable ((n : ℝ) * n) ?_
    filter_upwards [ae_le h0 hstep i, ae_succ_le hstep i] with ω h1 h2
    have h1' : (B i ω : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (B (i + 1) ω : ℝ) ≤ B i ω := by exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ B (i + 1) ω := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg h3 (by linarith))]
    nlinarith
  rw [variance_eq_sub hmem]
  have h2 := integral_comparisons_sq hB h0 hstep i
  have h1 := integral_comparisons hB h0 hstep i
  simp only [Pi.pow_apply] at h2 ⊢
  rw [h2, h1]

-- The variance is at most `3 n³`.
private lemma variance_bound (n i : ℕ) :
    (n.descFactorial 4 : ℝ) / 2 ^ (4 * (i + 1)) + 2 * n.descFactorial 3 / 2 ^ (3 * (i + 1)) +
        n.descFactorial 2 / 2 ^ (2 * (i + 1)) - (n * (n - 1) / 2 ^ (2 * (i + 1))) ^ 2 ≤
      3 * (n : ℝ) ^ 3 := by
  obtain ⟨-, d2, -, d4⟩ := cast_descFactorial_le_four n
  have h3 : (n.descFactorial 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast Nat.descFactorial_le_pow n 3
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : (n : ℝ) * (n - 1) * (n - 2) * (n - 3) ≤ (n * (n - 1)) ^ 2 := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> norm_num
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ n - 1)]
  have h2 : (n : ℝ) * (n - 1) ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      norm_num
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hp4 : (2 : ℝ) ^ (4 * (i + 1)) = (2 ^ (2 * (i + 1))) ^ 2 := by
    rw [← pow_mul]
    ring_nf
  have hp2 : (1 : ℝ) ≤ 2 ^ (2 * (i + 1)) := one_le_pow₀ (by norm_num)
  have hp3 : (1 : ℝ) ≤ 2 ^ (3 * (i + 1)) := one_le_pow₀ (by norm_num)
  have hdf3 : (0 : ℝ) ≤ n.descFactorial 3 := Nat.cast_nonneg _
  have hdf2 : (0 : ℝ) ≤ n.descFactorial 2 := Nat.cast_nonneg _
  have e4 : (n.descFactorial 4 : ℝ) / 2 ^ (4 * (i + 1)) - (n * (n - 1) / 2 ^ (2 * (i + 1))) ^ 2 =
      ((n : ℝ) * (n - 1) * (n - 2) * (n - 3) - (n * (n - 1)) ^ 2) / 2 ^ (4 * (i + 1)) := by
    rw [d4, hp4]
    field_simp
  have t4 : (n.descFactorial 4 : ℝ) / 2 ^ (4 * (i + 1)) -
      (n * (n - 1) / 2 ^ (2 * (i + 1))) ^ 2 ≤ 0 := by
    rw [e4]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have t3 : 2 * (n.descFactorial 3 : ℝ) / 2 ^ (3 * (i + 1)) ≤ 2 * (n : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have t2 : (n.descFactorial 2 : ℝ) / 2 ^ (2 * (i + 1)) ≤ (n : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity), d2]
    nlinarith
  linarith

-- Eq. (9), for explicit mean and variance and a depth `j n ≤ J`.
private lemma tendsto_cost {J : ℕ} {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ J) (c : ℕ → ℝ)
    (hc : c =O[atTop] fun _ => (1 : ℝ)) {E V : ℕ → ℝ}
    (hE : ∀ᶠ n in atTop, E n = n * (n - 1) / 2 ^ (2 * j n))
    (hV : ∀ᶠ n in atTop, 0 ≤ V n ∧ V n ≤ 3 * (n : ℝ) ^ 3) :
    Tendsto (fun n : ℕ => (E n + c n * √(V n)) / ((n : ℝ) ^ 2 / 2 ^ (2 * j n))) atTop
      (𝓝 1) := by
  set a : ℝ := 2 ^ (2 * J) with ha
  set g : ℕ → ℝ := fun n => √(V n) / ((n : ℝ) ^ 2 / 2 ^ (2 * j n)) with hg
  have hgle : ∀ᶠ n in atTop, g n ≤ √(3 * a ^ 2 / n) := by
    filter_upwards [eventually_ge_atTop 1, hj, hV] with n hn hjn hVn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb0 : (0 : ℝ) < 2 ^ (2 * j n) := by positivity
    have hb : (2 : ℝ) ^ (2 * j n) ≤ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have hb2 : ((2 : ℝ) ^ (2 * j n)) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0.le hb 2
    refine Real.le_sqrt_of_sq_le ?_
    have e : g n ^ 2 = V n * ((2 : ℝ) ^ (2 * j n)) ^ 2 / (n : ℝ) ^ 4 := by
      rw [hg, div_pow, Real.sq_sqrt hVn.1]
      field_simp
    rw [e]
    calc V n * ((2 : ℝ) ^ (2 * j n)) ^ 2 / (n : ℝ) ^ 4
        ≤ 3 * (n : ℝ) ^ 3 * a ^ 2 / (n : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul hVn.2 hb2 (by positivity) (by positivity))
            (by positivity)
      _ = 3 * a ^ 2 / n := by
          field_simp
  have hgt : Tendsto g atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => √(3 * a ^ 2 / n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat (3 * a ^ 2))
      simpa only [Function.comp_def, Real.sqrt_zero] using this
    exact squeeze_zero' (Eventually.of_forall fun n => by positivity) hgle hup
  have hcg : Tendsto (fun n => c n * g n) atTop (𝓝 0) :=
    (hc.mul (isBigO_refl g atTop)).trans_tendsto (by simpa using hgt)
  have hmain : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ) + c n * g n) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).add hcg
    simpa using this
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hE] with n hn hEn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hEn, hg]
  field_simp

end Halving

/-! ### The four results together -/

/-- **Shared recombination endpoints in coalescent IBD simulation** (Temple, Browning and
Thompson 2025, Eqs. (6)–(8), Proposition 1 and Theorem 1). Time is measured in units of `N`
generations for a population of `N` haploids. The statement has four parts.

1. **Segment lengths.** Let a lineage descend from an ancestor `m = N t ≥ 1` generations ago. In
   meiosis `i`, the first crossover to the right of the focal position is at distance `D i` and the
   first to the left at distance `E i` (in Morgans); these `2 m` distances are measurable,
   independent and exponential with rate `1`, the law of the first point of a rate-one Poisson
   process of crossovers. Then for every `w ≥ 0` the distance `R = min_i D i` to the first
   crossover on the right satisfies `P(R > w) = e^{-N t w}`, and the length `W = L + R` of the
   segment overlapping the focal position, with `L = min_i E i`, satisfies
   `P(W > w) = e^{-N t w} (1 + N t w)`.
2. **Coalescent times.** For Kingman holding times `T` of a sample of `n` haploids and
   `2 ≤ k ≤ n`, the expected time `E[T⁺_{n:k}] = E[∑_{l=k}^{n} T l]` until only `k - 1`
   lineages remain is `∑_{l=k}^{n} (l.choose 2)⁻¹ = 2 (1/(k - 1) - 1/n)`.
3. **Merging of endpoints.** If `R_{a,c}, R_{b,c}` are exponential with rate `u > 0` and
   `R_{c,e}` exponential with rate `v > 0`, all three measurable and independent, then
   `P(min(R_{a,c}, R_{b,c}, R_{c,e}) = R_{c,e}) = v / (2 u + v)`. For Kingman holding times of a
   sample of `n` and `1 ≤ j < k ≤ n`, if `u / 2 = E[T⁺_{n:(k+1)}]` and
   `v / 2 = E[T⁺_{n:(j+1)}] - E[T⁺_{n:(k+1)}]`, then
   `v / (2 u + v) = (1 - j/k) / (1 + j/k - 2j/n) = (k - j) n / (n k + n j - 2 k j)`; `u = 0`
   when `k = n`, and the ratio is `1` when `j = 1` and `k = n`. When `u = 0`, as at `k = n`,
   the branches below `c` have length zero and carry no crossover: as extended distances in
   `[0, ∞]`, `R_{a,c} = R_{b,c} = ∞` almost surely, and then
   `min(R_{a,c}, R_{b,c}, R_{c,e}) = R_{c,e}` with probability `1`, whatever `R_{c,e}`. Along any
   filter, if `1 ≤ j < k ≤ n` and `j / k → 0`, then `(k - j) n / (n k + n j - 2 k j) → 1`.
4. **Cost of deep coalescences.** Let the sizes `B i` be measurable, `B 0 = n` almost surely and,
   for every `i` and all `m, k`,
   `P(B i = m, B (i + 1) = k) = P(B i = m) C(m, k) 2^{-m}`: given `B i = m`, `B (i + 1)` is
   binomial with `m` trials and success probability `1/2`. Then for every `j ≥ 1`,
   `E[B j (B (j - 1) - B j)] = n (n - 1) 2^{-2j}`. If such sizes `B_n` are given for every `n`
   (on probability spaces that may depend on `n`), then for every bounded depth, a sequence
   `j n` with `1 ≤ j n ≤ J` for all large `n` and a fixed `J`, and every sequence `c n` that is
   bounded for large `n` (`c = O(1)`), with `X_n = B_n (j n) (B_n (j n - 1) - B_n (j n))`,
   `(E[X_n] + c n · Var[X_n]^{1/2}) / (n² 2^{-2 j n}) → 1` as `n → ∞`. -/
theorem shared_recombination_endpoints :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (N t : ℝ)
        (m : ℕ) (D E : Fin m → Ω → ℝ), 0 < m → (m : ℝ) = N * t →
        (∀ i, Measurable (D i)) → (∀ i, Measurable (E i)) →
        (∀ i, HasLaw (D i) (expMeasure 1) μ) → (∀ i, HasLaw (E i) (expMeasure 1) μ) →
        iIndepFun (Sum.elim D E) μ → ∀ w : ℝ, 0 ≤ w →
          μ.real {ω | w < ⨅ i, D i ω} = Real.exp (-(N * t * w)) ∧
          μ.real {ω | w < (⨅ i, E i ω) + ⨅ i, D i ω} =
            Real.exp (-(N * t * w)) * (1 + N * t * w)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (K : KingmanTimes μ n) (k : ℕ),
        2 ≤ k → k ≤ n →
          ∫ ω, ∑ l ∈ Icc k n, K.T l ω ∂μ = ∑ l ∈ Icc k n, ((l.choose 2 : ℕ) : ℝ)⁻¹ ∧
          ∑ l ∈ Icc k n, ((l.choose 2 : ℕ) : ℝ)⁻¹ = 2 * (1 / ((k : ℝ) - 1) - 1 / n)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (u v : ℝ)
        (Rac Rbc Rce : Ω → ℝ), 0 < u → 0 < v →
        Measurable Rac → Measurable Rbc → Measurable Rce →
        HasLaw Rac (expMeasure u) μ → HasLaw Rbc (expMeasure u) μ →
        HasLaw Rce (expMeasure v) μ → iIndepFun ![Rac, Rbc, Rce] μ →
          μ.real {ω | min (min (Rac ω) (Rbc ω)) (Rce ω) = Rce ω} = v / (2 * u + v)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Rac Rbc Rce : Ω → ℝ≥0∞), (∀ᵐ ω ∂μ, Rac ω = ∞) → (∀ᵐ ω ∂μ, Rbc ω = ∞) →
          μ.real {ω | min (min (Rac ω) (Rbc ω)) (Rce ω) = Rce ω} = 1) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (K : KingmanTimes μ n)
        (j k : ℕ) (u v : ℝ), 1 ≤ j → j < k → k ≤ n →
        u / 2 = ∫ ω, ∑ l ∈ Icc (k + 1) n, K.T l ω ∂μ →
        v / 2 = ∫ ω, ∑ l ∈ Icc (j + 1) n, K.T l ω ∂μ - ∫ ω, ∑ l ∈ Icc (k + 1) n, K.T l ω ∂μ →
          v / (2 * u + v) = (1 - j / k) / (1 + j / k - 2 * j / n) ∧
          v / (2 * u + v) = (k - j) * n / (n * k + n * j - 2 * k * j) ∧
          (k = n → u = 0) ∧ (j = 1 → k = n → v / (2 * u + v) = 1)) ∧
    (∀ {ι : Type u} (l : Filter ι) (j k n : ι → ℕ), (∀ i, 1 ≤ j i ∧ j i < k i ∧ k i ≤ n i) →
        Tendsto (fun i => (j i : ℝ) / k i) l (𝓝 0) →
          Tendsto (fun i => ((k i : ℝ) - j i) * n i / (n i * k i + n i * j i - 2 * k i * j i))
            l (𝓝 1)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
        (B : ℕ → Ω → ℕ), (∀ i, Measurable (B i)) → (∀ᵐ ω ∂μ, B 0 ω = n) →
        (∀ i m k, μ.real {ω | B i ω = m ∧ B (i + 1) ω = k} =
          μ.real {ω | B i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) →
        ∀ j, 1 ≤ j →
          ∫ ω, (B j ω : ℝ) * ((B (j - 1) ω : ℝ) - B j ω) ∂μ = n * (n - 1) / 2 ^ (2 * j)) ∧
    (∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
        [∀ n, IsProbabilityMeasure (μ n)] (B : ∀ n, ℕ → Ω n → ℕ),
        (∀ n i, Measurable (B n i)) → (∀ n, ∀ᵐ ω ∂μ n, B n 0 ω = n) →
        (∀ n i m k, (μ n).real {ω | B n i ω = m ∧ B n (i + 1) ω = k} =
          (μ n).real {ω | B n i ω = m} * ((m.choose k : ℝ) / 2 ^ m)) →
        ∀ (J : ℕ) (j : ℕ → ℕ), (∀ᶠ n in atTop, 1 ≤ j n ∧ j n ≤ J) →
        ∀ c : ℕ → ℝ, c =O[atTop] (fun _ => (1 : ℝ)) →
          Tendsto (fun n : ℕ =>
            (∫ ω, (B n (j n) ω : ℝ) * ((B n (j n - 1) ω : ℝ) - B n (j n) ω) ∂μ n +
              c n * √(Var[fun ω => (B n (j n) ω : ℝ) * ((B n (j n - 1) ω : ℝ) - B n (j n) ω);
                μ n])) / ((n : ℝ) ^ 2 / 2 ^ (2 * j n))) atTop (𝓝 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _ N t m D E hm hNt hDm hEm hD hE hind w hw
    rw [← hNt]
    exact segment_lengths hm hDm hEm hD hE hind hw
  · intro Ω _ μ n K k hk hkn
    exact ⟨integral_sum_Icc K hk, sum_Icc_inv_choose_two hk (by omega)⟩
  · intro Ω _ μ _ u v X Y Z hu hv hXm hYm hZm hX hY hZ hind
    exact measureReal_min_eq hu hv hXm hYm hZm hX hY hZ hind
  · intro Ω _ μ _ X Y Z hX hY
    have hset : {ω | min (min (X ω) (Y ω)) (Z ω) = Z ω} =ᵐ[μ] (Set.univ : Set Ω) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hX, hY] with ω h1 h2
      simp [h1, h2]
    rw [measureReal_congr hset, probReal_univ]
  · intro Ω _ μ n K j k u v hj hjk hkn hu hv
    exact merge_ratio K hj hjk hkn hu hv
  · intro ι l j k n h hjk
    exact tendsto_merge_ratio h hjk
  · intro Ω _ μ _ n B hB h0 hstep j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simpa using integral_comparisons hB h0 hstep i
  · intro Ω _ μ _ B hB h0 hstep J j hj c hc
    refine tendsto_cost (hj.mono fun _ h => h.2) c hc ?_ ?_
    · filter_upwards [hj] with n hn
      obtain ⟨i, hi⟩ : ∃ i, j n = i + 1 := ⟨j n - 1, by omega⟩
      rw [hi, Nat.add_sub_cancel]
      exact integral_comparisons (hB n) (h0 n) (hstep n) i
    · filter_upwards [hj] with n hn
      obtain ⟨i, hi⟩ : ∃ i, j n = i + 1 := ⟨j n - 1, by omega⟩
      rw [hi, Nat.add_sub_cancel]
      refine ⟨variance_nonneg _ _, ?_⟩
      rw [variance_comparisons (hB n) (h0 n) (hstep n) i]
      exact variance_bound n i

end Domains.Biology.PopulationGenetics.Coalescent.IBDSharedEndpoints
