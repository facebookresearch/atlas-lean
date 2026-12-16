/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Basic

/-!
# Poisson races and Poisson-sampled cell counts

Two independent Poisson counts `X ~ Po(a)` and `Y ~ Po(b)` *race* against each other. This file
bounds the race probabilities in terms of `(√a - √b)²`:

* `poissonRace_le`: for `b ≤ a`, `P(X ≤ Y) ≤ exp (-(√a - √b)²)` (a Chernoff bound);
* `le_poissonTie`: `exp (-(√a - √b)²) / (e⁴ (√(a b) + 1)) ≤ P(X = Y)`.

It also records two splitting facts for independent Poisson counts:

* `map_sums_pi_poissonMeasure`: for independent `Nᵢ ~ Po(rᵢ)` and a predicate `p`, the two
  group totals `∑_{p i} Nᵢ` and `∑_{¬ p i} Nᵢ` are independent Poisson counts with the summed
  rates;
* `poissonMeasure_bind_histogram`: a `Po(r)` number of independent draws from a law `ν` on a
  finite set has independent `Po(r ν{c})` cell counts.

## References

* G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair
  reads*, arXiv:1502.01975 (2015), Section III and Appendix A (Poisson races).
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

private lemma hasSum_pow_mul_poisson (r : ℝ≥0) (s : ℝ) :
    HasSum (fun n : ℕ => s ^ n * (exp (-r) * r ^ n / n !)) (exp (r * (s - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((s * r : ℝ))).mul_left (exp (-r)) using 1
  · funext n
    rw [mul_pow]
    ring
  · rw [← exp_eq_exp_ℝ, ← exp_add]
    congr 1
    ring

private lemma lintegral_ofReal_pow_poisson (r : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ n, ENNReal.ofReal (s ^ n) ∂(poissonMeasure r) = ENNReal.ofReal (exp (r * (s - 1))) := by
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton]
  rw [← (hasSum_pow_mul_poisson r s).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hasSum_pow_mul_poisson r s).summable]
  congr 1
  funext n
  rw [← ENNReal.ofReal_mul (by positivity)]

/-- **Chernoff bound for a Poisson race.** For independent `X ~ Po(a)` and `Y ~ Po(b)` with
`b ≤ a`, the slower count catches up with probability
`P(X ≤ Y) ≤ exp (-(√a - √b)²)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races), Eq. (34). -/
theorem poissonRace_le {a b : ℝ≥0} (hba : b ≤ a) :
    ((poissonMeasure a).prod (poissonMeasure b)) {z | z.1 ≤ z.2} ≤
      ENNReal.ofReal (exp (-(√(a : ℝ) - √(b : ℝ)) ^ 2)) := by
  rcases eq_zero_or_pos b with hb | hb
  · subst hb
    have h0 : poissonMeasure 0 = Measure.dirac 0 := poissonMeasure_zero
    rw [h0, Measure.prod_dirac, Measure.map_apply measurable_prodMk_right
      (measurableSet_le measurable_fst measurable_snd)]
    have hs : (fun x : ℕ => (x, (0 : ℕ))) ⁻¹' {z : ℕ × ℕ | z.1 ≤ z.2} = {0} := by
      ext x
      simp
    rw [hs, poissonMeasure_singleton]
    simp
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have ha' : (0 : ℝ) < a := lt_of_lt_of_le hb' (by exact_mod_cast hba)
    set u : ℝ := √(a : ℝ) with hu
    set v : ℝ := √(b : ℝ) with hv
    have hu0 : 0 < u := Real.sqrt_pos.2 ha'
    have hv0 : 0 < v := Real.sqrt_pos.2 hb'
    have hvu : v ≤ u := Real.sqrt_le_sqrt (by exact_mod_cast hba)
    have hau : (a : ℝ) = u ^ 2 := (Real.sq_sqrt ha'.le).symm
    have hbv : (b : ℝ) = v ^ 2 := (Real.sq_sqrt hb'.le).symm
    set s : ℝ := u / v with hs
    have hs1 : 1 ≤ s := (one_le_div hv0).2 hvu
    have hs0 : 0 < s := by positivity
    have hmeas : MeasurableSet {z : ℕ × ℕ | z.1 ≤ z.2} :=
      measurableSet_le measurable_fst measurable_snd
    calc ((poissonMeasure a).prod (poissonMeasure b)) {z | z.1 ≤ z.2}
        = ∫⁻ z, {z : ℕ × ℕ | z.1 ≤ z.2}.indicator 1 z
            ∂((poissonMeasure a).prod (poissonMeasure b)) := (lintegral_indicator_one hmeas).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (s⁻¹ ^ z.1) * ENNReal.ofReal (s ^ z.2)
            ∂((poissonMeasure a).prod (poissonMeasure b)) := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z.1 ≤ z.2
          · rw [Set.indicator_of_mem hz, Pi.one_apply, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
            exact pow_le_pow_right₀ hs1 hz
          · rw [Set.indicator_of_notMem hz]
            exact zero_le
      _ = (∫⁻ x, ENNReal.ofReal (s⁻¹ ^ x) ∂(poissonMeasure a)) *
            ∫⁻ y, ENNReal.ofReal (s ^ y) ∂(poissonMeasure b) :=
          lintegral_prod_mul (f := fun x : ℕ => ENNReal.ofReal (s⁻¹ ^ x))
            (g := fun y : ℕ => ENNReal.ofReal (s ^ y)) (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aemeasurable
      _ = ENNReal.ofReal (exp (a * (s⁻¹ - 1))) * ENNReal.ofReal (exp (b * (s - 1))) := by
          rw [lintegral_ofReal_pow_poisson a (by positivity),
            lintegral_ofReal_pow_poisson b hs0.le]
      _ = ENNReal.ofReal (exp (-(u - v) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          congr 2
          rw [hau, hbv, hs]
          field_simp
          ring

private lemma factorial_le_stirling {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one]
    at hanti
  have hpos : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
    positivity
  have hseq : ((m + 1) ! : ℝ) =
      Stirling.stirlingSeq (m + 1) * (√(2 * ((m + 1 : ℕ) : ℝ)) *
        (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ hpos.ne']
  rw [hseq]
  calc Stirling.stirlingSeq (m + 1) * (√(2 * ((m + 1 : ℕ) : ℝ)) *
        (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1))
      ≤ exp 1 / √2 * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right hanti hpos.le
    _ = exp 1 * √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : (0 : ℝ) < √2 := by positivity
        field_simp

private lemma exp_div_le_pow_div_sq (r : ℝ) (hr : 0 ≤ r) :
    exp (2 * r) / (exp 4 * (r + 1)) ≤ r ^ (2 * ⌊r⌋₊) / ((⌊r⌋₊ ! : ℝ)) ^ 2 := by
  set k := ⌊r⌋₊ with hkdef
  have hkr : (k : ℝ) ≤ r := Nat.floor_le hr
  have hrk : r < k + 1 := Nat.lt_floor_add_one r
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk]
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one]
    rw [hk, Nat.cast_zero, zero_add] at hrk
    rw [div_le_one (by positivity)]
    calc exp (2 * r) ≤ exp 4 := exp_le_exp.2 (by linarith)
      _ ≤ exp 4 * (r + 1) := le_mul_of_one_le_right (exp_pos _).le (by linarith)
  · have hk1 : 1 ≤ k := hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hst := factorial_le_stirling hk1
    have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hsq : ((k ! : ℝ)) ^ 2 ≤ exp 1 ^ 2 * k * (k : ℝ) ^ (2 * k) / exp 1 ^ (2 * k) := by
      calc ((k ! : ℝ)) ^ 2 ≤ (exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k) ^ 2 :=
            pow_le_pow_left₀ hfac.le hst 2
        _ = exp 1 ^ 2 * k * (k : ℝ) ^ (2 * k) / exp 1 ^ (2 * k) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hk0.le]
            ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hexp : exp (2 * r) ≤ exp 1 ^ (2 * k + 2) := by
      rw [Real.exp_one_pow]
      exact exp_le_exp.2 (by push_cast; linarith)
    have hpow : (k : ℝ) ^ (2 * k) ≤ r ^ (2 * k) := pow_le_pow_left₀ hk0.le hkr _
    have he1 : 0 < exp 1 ^ (2 * k) := by positivity
    have he4 : exp 4 = exp 1 ^ 4 := by rw [Real.exp_one_pow]; norm_num
    calc exp (2 * r) * ((k ! : ℝ)) ^ 2
        ≤ exp 1 ^ (2 * k + 2) * (exp 1 ^ 2 * k * (k : ℝ) ^ (2 * k) / exp 1 ^ (2 * k)) :=
          mul_le_mul hexp hsq (by positivity) (by positivity)
      _ = exp 1 ^ 4 * k * (k : ℝ) ^ (2 * k) := by
          field_simp
          ring
      _ ≤ exp 1 ^ 4 * (r + 1) * r ^ (2 * k) := by
          gcongr
          linarith
      _ = r ^ (2 * k) * (exp 4 * (r + 1)) := by
          rw [he4]
          ring

/-- **Lower bound for a tie of two Poisson counts.** For independent `X ~ Po(a)` and
`Y ~ Po(b)`, `P(X = Y) ≥ exp (-(√a - √b)²) / (e⁴ (√(a b) + 1))`. The bound comes from the single
atom `X = Y = ⌊√(a b)⌋` and Stirling's bound on the factorial.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races), Eq. (35); the constant
factor here differs from that display. -/
theorem le_poissonTie (a b : ℝ≥0) :
    ENNReal.ofReal (exp (-(√(a : ℝ) - √(b : ℝ)) ^ 2) / (exp 4 * (√((a : ℝ) * b) + 1))) ≤
      ((poissonMeasure a).prod (poissonMeasure b)) {z | z.1 = z.2} := by
  set r : ℝ := √((a : ℝ) * b) with hr
  set k := ⌊r⌋₊ with hk
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsub : ({(k, k)} : Set (ℕ × ℕ)) ⊆ {z | z.1 = z.2} := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rfl
  refine le_trans ?_ (measure_mono hsub)
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, poissonMeasure_singleton,
    poissonMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha : (0 : ℝ) ≤ a := a.2
  have hb : (0 : ℝ) ≤ b := b.2
  have hrr : r ^ 2 = (a : ℝ) * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hsq : (√(a : ℝ) - √(b : ℝ)) ^ 2 = (a : ℝ) + b - 2 * r := by
    rw [hr, Real.sqrt_mul ha, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  have hkey := exp_div_le_pow_div_sq r hr0
  have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hab : (a : ℝ) ^ k * (b : ℝ) ^ k = r ^ (2 * k) := by
    rw [← mul_pow, ← hrr, ← pow_mul]
  calc exp (-(√(a : ℝ) - √(b : ℝ)) ^ 2) / (exp 4 * (r + 1))
      = exp (-((a : ℝ) + b)) * (exp (2 * r) / (exp 4 * (r + 1))) := by
        rw [hsq, mul_div_assoc', ← exp_add]
        congr 2
        ring
    _ ≤ exp (-((a : ℝ) + b)) * (r ^ (2 * k) / ((k ! : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hkey (exp_pos _).le
    _ = exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) * (exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ)) := by
        rw [← hab, neg_add, exp_add]
        field_simp

/-- **Group totals of independent Poisson counts.** Let `Nᵢ ~ Po(rᵢ)` be independent over a
finite index set and let `p` be a predicate on the indices. The pair of group totals
`(∑_{i, p i} Nᵢ, ∑_{i, ¬ p i} Nᵢ)` has the product law `Po(∑_{p i} rᵢ) ⊗ Po(∑_{¬ p i} rᵢ)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section IV-A, proof of Theorem 4.1 (a sum of
independent Poisson counts is a Poisson count with the summed rate). -/
theorem map_sums_pi_poissonMeasure {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (p : ι → Prop)
    [DecidablePred p] :
    (Measure.pi fun i => poissonMeasure (r i)).map
        (fun N : ι → ℕ => (∑ i with p i, N i, ∑ i with ¬ p i, N i)) =
      (poissonMeasure (∑ i with p i, r i)).prod (poissonMeasure (∑ i with ¬ p i, r i)) := by
  have he := measurePreserving_piEquivPiSubtypeProd (fun i => poissonMeasure (r i)) p
  have hfun : (fun N : ι → ℕ => (∑ i with p i, N i, ∑ i with ¬ p i, N i)) =
      Prod.map (fun M : Subtype p → ℕ => ∑ i, M i) (fun M : {i // ¬ p i} → ℕ => ∑ i, M i) ∘
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℕ) p) := by
    funext N
    simp only [Function.comp_apply]
    refine Prod.ext ?_ ?_
    · exact Finset.sum_subtype _ (fun x => by simp) _
    · exact Finset.sum_subtype _ (fun x => by simp) _
  rw [hfun, ← Measure.map_map (measurable_of_countable _) he.measurable, he.map_eq,
    ← Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
    map_sum_pi_poissonMeasure, map_sum_pi_poissonMeasure]
  congr 2
  · exact (Finset.sum_subtype _ (fun x => by simp) _).symm
  · exact (Finset.sum_subtype _ (fun x => by simp) _).symm

/-- **Poisson sampling splits cell counts.** Draw a `Po(r)` number `N` of points and then `N`
independent points with law `ν` on a finite set; record how many points fall in each cell `c`.
The cell counts are independent with `Po(r ν{c})` laws.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (Poisson splitting of a Poisson number of
reads). -/
theorem poissonMeasure_bind_histogram {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (r : ℝ≥0) (ν : Measure ι)
    [IsProbabilityMeasure ν] :
    (poissonMeasure r).bind
        (fun N => (Measure.pi fun _ : Fin N => ν).map (fun (x : Fin N → ι) c => #{j | x j = c})) =
      Measure.pi fun c => poissonMeasure (r * (ν.real {c}).toNNReal) := by
  set q : ι → ℝ := fun c => ν.real {c} with hq
  have hq0 : ∀ c, 0 ≤ q c := fun _ => measureReal_nonneg
  have hq1 : ∑ c, q c = 1 := by simp [hq]
  have hmap (N : ℕ) :
      (Measure.pi fun _ : Fin N => ν).map (fun (x : Fin N → ι) c => #{j | x j = c}) =
      (multinomial N q hq0 hq1).toMeasure := by
    have hX : ∀ j : Fin N, HasLaw (fun x : Fin N → ι => x j) ν (Measure.pi fun _ => ν) :=
      fun j => (measurePreserving_eval (fun _ : Fin N => ν) j).hasLaw
    have hind : iIndepFun (fun (j : Fin N) (x : Fin N → ι) => x j) (Measure.pi fun _ => ν) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    exact (iIndepFun.hasLaw_fin_histogram hX hind).map_eq
  simp_rw [hmap]
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.bind_apply (measurableSet_singleton x) (measurable_of_countable _).aemeasurable,
    lintegral_countable', Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), multinomial_apply,
    poissonMeasure_singleton]
  set N := ∑ c, x c with hN
  rw [tsum_eq_single N]
  · rw [← ENNReal.ofReal_mul (multinomialReal_nonneg hq0 x),
      ← ENNReal.ofReal_prod_of_nonneg (fun c _ => by positivity)]
    congr 1
    rw [multinomialReal_eq_factorial_div hN.symm]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ measureReal_nonneg]
    have hprod : ∏ c, exp (-((r : ℝ) * q c)) * ((r : ℝ) * q c) ^ x c / ((x c)! : ℝ) =
        exp (-(r : ℝ)) * (r : ℝ) ^ N * (∏ c, q c ^ x c) / ∏ c, ((x c)! : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hN, Finset.sum_neg_distrib,
        ← Finset.mul_sum, hq1, mul_one]
      ring
    simp only [hq] at hprod ⊢
    rw [hprod]
    have hN! : (N ! : ℝ) ≠ 0 := by positivity
    have hP : (∏ c, ((x c)! : ℝ)) ≠ 0 := by positivity
    field_simp
  · intro M hM
    rw [multinomialReal_of_sum_ne (Ne.symm (by simpa [hN] using hM)), ENNReal.ofReal_zero,
      zero_mul]

end ProbabilityTheory
