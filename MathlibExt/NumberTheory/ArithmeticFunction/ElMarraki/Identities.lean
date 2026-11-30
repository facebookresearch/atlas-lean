/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core identities and analytic estimates for El Marraki (1995)

Proves the unconditional convolution identities and elementary partial-sum estimates underlying
M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), 407–433:

* `el_marraki_lemma3`: Hyperbola identity (3.4) linking $N(x) = \sum_{n \le x} \mu(n) \log n$,
  $M(x) = \sum_{n \le x} \mu(n)$, and $\rho(x) = \psi(x) - \lfloor x \rfloor$.
* `el_marraki_eq35`: Partial-summation recovery identity (3.5) expressing $M(x)$ in terms of
  $N(x)$ and $\int_C^x \frac{N(u)}{u (\log u)^2}\,du$ for $1 < C \le x$.
* `sum_abs_moebius_div_le`: El Marraki Lemma 1 (2.1),
  $\sum_{n \le x} |\mu(n)| / n < (6 / \pi^2) \log x + 1.166$ for $x \ge 1600$.
* `sum_abs_vonMangoldt_sub_one_div_le`: El Marraki equation (3.1),
  $\sum_{k \le y} |\Lambda(k) - 1| / k < 2 \log y - 2 \log \log y$ for $y \ge e^{20}$.
-/

namespace MetaMathlibExt.ElMarraki

open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open MeasureTheory

/-- **Summatory Möbius (Mertens) function.** For a real number $x$,
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$, where $\mu$ is the Möbius function. -/
@[expose] public noncomputable def M (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)

/-- **Logarithmically weighted Möbius summatory function.** For a real number $x$,
$N(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n) \log n$, where $\mu$ is the Möbius
function. -/
@[expose] public noncomputable def N (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * Real.log n

/-- **Chebyshev prime-power remainder.** For a real number $x$,
$\rho(x) = \psi(x) - \lfloor x \rfloor$, where $\psi(x) = \sum_{1 \le n \le \lfloor x \rfloor}
\Lambda(n)$ is Chebyshev's second function (`Chebyshev.psi`). -/
@[expose] public noncomputable def rho (x : ℝ) : ℝ :=
  Chebyshev.psi x - (⌊x⌋₊ : ℝ)

/-- **Squarefree counting function.** For a real number $x$,
$Q(x) = \sum_{1 \le n \le \lfloor x \rfloor} |\mu(n)|$, counting the squarefree positive
integers at most $\lfloor x \rfloor$. -/
@[expose] public noncomputable def Q (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)|

private lemma abs_moebius_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  by_cases hsqf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · have hμ0 : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [hsqf]
    simp [hμ0]

private lemma measurable_natFloor : Measurable (fun u : ℝ => ⌊u⌋₊) := by
  intro s _
  have hpre : (fun u : ℝ => ⌊u⌋₊) ⁻¹' s = ⋃ n ∈ s, (fun u : ℝ => ⌊u⌋₊) ⁻¹' {n} := by
    ext u; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · have hset : (fun u : ℝ => ⌊u⌋₊) ⁻¹' {0} = Set.Iio 1 := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, Nat.floor_eq_zero]
    rw [hset]; exact measurableSet_Iio
  · have hset : (fun u : ℝ => ⌊u⌋₊) ⁻¹' {n} = Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro h; subst h
        have hu0 : 0 ≤ u := by
          by_contra hlt; push Not at hlt
          exact hn0 (Nat.floor_eq_zero.mpr (by linarith))
        exact ⟨Nat.floor_le hu0, by push_cast; exact Nat.lt_floor_add_one u⟩
      · rintro ⟨h1, h2⟩
        have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg n) h1
        exact (Nat.floor_eq_iff hu0).mpr ⟨h1, by push_cast at h2; exact h2⟩
    rw [hset]; exact measurableSet_Ico

/-! ### Part 1: Dirichlet convolution identity `μ * Λ = -(μ · log)` and Hyperbola Lemma 3 -/

private lemma sum_moebius_mul_vonMangoldt (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * Λ (n / d) = -(μ n : ℝ) * Real.log n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  let f : ArithmeticFunction ℝ :=
    ⟨fun k => (μ k : ℝ) * Real.log k, by simp⟩
  have hconv : f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log = 0 := by
    ext k
    simp only [add_apply, zero_apply,
      ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.intCoe_apply]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    rw [Nat.sum_divisorsAntidiagonal (fun d e => f d * ((ArithmeticFunction.zeta e : ℕ) : ℝ)),
        Nat.sum_divisorsAntidiagonal (fun d e => (μ d : ℝ) * ArithmeticFunction.log e),
        ← Finset.sum_add_distrib]
    have hterm : ∀ d ∈ k.divisors,
        f d * ((ArithmeticFunction.zeta (k / d) : ℕ) : ℝ) +
          (μ d : ℝ) * ArithmeticFunction.log (k / d) = (μ d : ℝ) * Real.log k := by
      intro d hd
      have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hk0 hdvd
      have hdiv0 : k / d ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd⟩
      simp only [f, ArithmeticFunction.coe_mk, ArithmeticFunction.zeta_apply, hdiv0, ↓reduceIte,
        Nat.cast_one, mul_one, ArithmeticFunction.log_apply]
      have hmul : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [← mul_add, ← Real.log_mul (by exact_mod_cast hd0) (by exact_mod_cast hdiv0), hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have hZ : ∑ d ∈ k.divisors, (μ d : ℤ) = 0 := by
        have h := congr_arg (fun g : ArithmeticFunction ℤ => g k)
          ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hk1, ↓reduceIte,
          ArithmeticFunction.natCoe_apply] at h
        rw [← h, Nat.sum_divisorsAntidiagonal
          (fun d e => (μ d : ℤ) * ((ArithmeticFunction.zeta e : ℕ) : ℤ))]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdiv0 : k / d ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero hk0 (Nat.dvd_of_mem_divisors hd),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.dvd_of_mem_divisors hd)⟩
        simp [ArithmeticFunction.zeta_apply, hdiv0]
      have hR : ∑ d ∈ k.divisors, (μ d : ℝ) = 0 := by exact_mod_cast hZ
      rw [hR, zero_mul]
  have hmul_mu := congr_arg (fun g : ArithmeticFunction ℝ => g * (μ : ArithmeticFunction ℝ)) hconv
  simp only [zero_mul, add_mul, mul_assoc] at hmul_mu
  have hzm : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ) = 1 := by
    simp
  have hlm : ArithmeticFunction.log * (μ : ArithmeticFunction ℝ) = Λ :=
    ArithmeticFunction.log_mul_moebius_eq_vonMangoldt
  rw [hzm, mul_one, hlm] at hmul_mu
  have hval := congr_arg (fun g : ArithmeticFunction ℝ => g n) hmul_mu
  rw [add_apply, zero_apply, ArithmeticFunction.mul_apply] at hval
  change (μ n : ℝ) * Real.log n +
      ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Λ x.2 = 0 at hval
  rw [Nat.sum_divisorsAntidiagonal (fun d e => (μ d : ℝ) * Λ e)] at hval
  linarith

private lemma dirichlet_hyperbola (f g : ℕ → ℝ) {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, f d * g (n / d) =
      (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, g k * ∑ j ∈ Finset.Icc 1 ⌊x / k⌋₊, f j) +
      (∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, f j * ∑ k ∈ Finset.Icc 1 ⌊x / j⌋₊, g k) -
      (∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, f j) * (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, g k) := by
  have hx0 : 0 < x := by linarith
  let P : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 ⌊x⌋₊) ×ˢ (Finset.Icc 1 ⌊x⌋₊)).filter (fun p => p.1 * p.2 ≤ ⌊x⌋₊)
  let A : Finset (ℕ × ℕ) := P.filter (fun p => p.2 ≤ ⌊y⌋₊)
  let B : Finset (ℕ × ℕ) := P.filter (fun p => p.1 ≤ ⌊x / y⌋₊)
  have hP_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ p ∈ P, f p.1 * g p.2 := by
    rw [← Finset.sum_sigma (Finset.Icc 1 ⌊x⌋₊) (fun n => n.divisors)
      (fun q => f q.2 * g (q.1 / q.2))]
    refine Finset.sum_nbij (fun q => (q.2, q.1 / q.2)) ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
      have hdle : d ≤ n := Nat.le_of_dvd hq.1.1 hq.2.1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hq.2.1
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hd0, hdle.trans hq.1.2⟩, ⟨Nat.div_pos hdle hd0, (Nat.div_le_self n d).trans hq.1.2⟩⟩,
        by rw [hmul]; exact hq.1.2⟩
    · rintro ⟨n₁, d₁⟩ hq₁ ⟨n₂, d₂⟩ hq₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq₁ hq₂
      have hd : d₁ = d₂ := congr_arg Prod.fst heq
      have hq : n₁ / d₁ = n₂ / d₂ := congr_arg Prod.snd heq
      have hn : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' hq₁.2.1, ← Nat.mul_div_cancel' hq₂.2.1, hq, hd]
      exact Sigma.ext hn (heq_of_eq hd)
    · rintro ⟨j, k⟩ hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨j * k, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩, dvd_mul_right j k,
          (Nat.mul_pos hp.1.1.1 hp.1.2.1).ne'⟩
      · exact Prod.ext rfl (Nat.mul_div_cancel_left k hp.1.1.1)
    · rintro ⟨n, d⟩ _; rfl
  have hAB_union : A ∪ B = P := by
    ext ⟨j, k⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases hk : k ≤ ⌊y⌋₊
      · exact Or.inl ⟨hp, hk⟩
      · right
        refine ⟨hp, ?_⟩
        push Not at hk
        have hky : y < (k : ℝ) := (Nat.floor_lt hy.le).mp hk
        have hjk : ((j * k : ℕ) : ℝ) ≤ x := by
          have hle : j * k ≤ ⌊x⌋₊ := (Finset.mem_filter.mp hp).2
          exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hx0.le)
        push_cast at hjk
        have hj_le : (j : ℝ) ≤ x / y := by
          rw [le_div_iff₀ hy]
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith
        exact (Nat.le_floor_iff (div_nonneg hx0.le hy.le)).mpr hj_le
  have hAB_inter : A ∩ B = (Finset.Icc 1 ⌊x / y⌋₊) ×ˢ (Finset.Icc 1 ⌊y⌋₊) := by
    ext ⟨j, k⟩
    simp only [A, B, P, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨hj1, _⟩, ⟨hk1, _⟩⟩, _⟩, hk⟩, ⟨_, hj⟩⟩
      exact ⟨⟨hj1, hj⟩, ⟨hk1, hk⟩⟩
    · rintro ⟨⟨hj1, hjle⟩, ⟨hk1, hkle⟩⟩
      have hjk_r : ((j * k : ℕ) : ℝ) ≤ x := by
        have hjr : (j : ℝ) ≤ x / y := (Nat.le_floor_iff (div_nonneg hx0.le hy.le)).mp hjle
        have hkr : (k : ℝ) ≤ y := (Nat.le_floor_iff hy.le).mp hkle
        push_cast
        have := mul_le_mul hjr hkr (Nat.cast_nonneg k) (div_nonneg hx0.le hy.le)
        rwa [div_mul_cancel₀ _ hy.ne'] at this
      have hjk : j * k ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr hjk_r
      have hjx : j ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_right j hk1) hjk
      have hkx : k ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left k hj1) hjk
      exact ⟨⟨⟨⟨⟨hj1, hjx⟩, ⟨hk1, hkx⟩⟩, hjk⟩, hkle⟩, ⟨⟨⟨⟨hj1, hjx⟩, ⟨hk1, hkx⟩⟩, hjk⟩, hjle⟩⟩
  have hsumA : ∑ p ∈ A, f p.1 * g p.2 =
      ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, g k * ∑ j ∈ Finset.Icc 1 ⌊x / k⌋₊, f j := by
    have hrewrite : ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, g k * ∑ j ∈ Finset.Icc 1 ⌊x / k⌋₊, f j =
        ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).sigma (fun k => Finset.Icc 1 ⌊x / k⌋₊), f q.2 * g q.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hrewrite]
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp
      simp only [A, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨⟨hj1, _⟩, ⟨hk1, _⟩⟩, hjk_n⟩, hky⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hjk : ((j * k : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hjk_n).trans (Nat.floor_le hx0.le)
      push_cast at hjk
      have hjle : (j : ℝ) ≤ x / k := (le_div_iff₀ hk0).mpr hjk
      exact ⟨⟨hk1, hky⟩, ⟨hj1, (Nat.le_floor_iff (by positivity)).mpr hjle⟩⟩
    · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq
      have hk : k₁ = k₂ := congr_arg Sigma.fst heq
      have hj : j₁ = j₂ := by have := congr_arg Sigma.snd heq; simpa using this
      exact Prod.ext hj hk
    · rintro ⟨k, j⟩ hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hq.1.1
      have hjr : (j : ℝ) ≤ x / k := (Nat.le_floor_iff (by positivity)).mp hq.2.2
      have hjk_r : ((j * k : ℕ) : ℝ) ≤ x := by push_cast; exact (le_div_iff₀ hk0).mp hjr
      have hjk : j * k ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr hjk_r
      refine ⟨(j, k), ?_, rfl⟩
      simp only [A, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hq.2.1, le_trans (Nat.le_mul_of_pos_right j hq.1.1) hjk⟩,
        ⟨hq.1.1, le_trans (Nat.le_mul_of_pos_left k hq.2.1) hjk⟩⟩, hjk⟩, hq.1.2⟩
    · rintro ⟨j, k⟩ _; rfl
  have hsumB : ∑ p ∈ B, f p.1 * g p.2 =
      ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, f j * ∑ k ∈ Finset.Icc 1 ⌊x / j⌋₊, g k := by
    have hrewrite : ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, f j * ∑ k ∈ Finset.Icc 1 ⌊x / j⌋₊, g k =
        ∑ q ∈ (Finset.Icc 1 ⌊x / y⌋₊).sigma (fun j => Finset.Icc 1 ⌊x / j⌋₊), f q.1 * g q.2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hrewrite]
    refine Finset.sum_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp
      simp only [B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨⟨hj1, _⟩, ⟨hk1, _⟩⟩, hjk_n⟩, hjxy⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
      have hjk : ((j * k : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hjk_n).trans (Nat.floor_le hx0.le)
      push_cast at hjk
      have hkle : (k : ℝ) ≤ x / j := (le_div_iff₀ hj0).mpr (by linarith)
      exact ⟨⟨hj1, hjxy⟩, ⟨hk1, (Nat.le_floor_iff (by positivity)).mpr hkle⟩⟩
    · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq
      have hj : j₁ = j₂ := congr_arg Sigma.fst heq
      have hk : k₁ = k₂ := by have := congr_arg Sigma.snd heq; simpa using this
      exact Prod.ext hj hk
    · rintro ⟨j, k⟩ hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hq.1.1
      have hkr : (k : ℝ) ≤ x / j := (Nat.le_floor_iff (by positivity)).mp hq.2.2
      have hjk_r : ((j * k : ℕ) : ℝ) ≤ x := by push_cast; linarith [(le_div_iff₀ hj0).mp hkr]
      have hjk : j * k ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr hjk_r
      refine ⟨(j, k), ?_, rfl⟩
      simp only [B, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hq.1.1, le_trans (Nat.le_mul_of_pos_right j hq.2.1) hjk⟩,
        ⟨hq.2.1, le_trans (Nat.le_mul_of_pos_left k hq.1.1) hjk⟩⟩, hjk⟩, hq.1.2⟩
    · rintro ⟨j, k⟩ _; rfl
  have hsumInter : ∑ p ∈ A ∩ B, f p.1 * g p.2 =
      (∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, f j) * (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, g k) := by
    rw [hAB_inter, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have hinc := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p : ℕ × ℕ => f p.1 * g p.2)
  rw [hAB_union, hsumA, hsumB, hsumInter] at hinc
  rw [hP_eq]
  linarith

private lemma psi_eq_sum_Icc_one (t : ℝ) :
    Chebyshev.psi t = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k := by
  rw [Chebyshev.psi_eq_sum_Icc]
  have hsplit : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

/-- **El Marraki's hyperbola identity for the logarithmically weighted Möbius sum.** Let
$M(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n)$ (`M`),
$N(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n) \log n$ (`N`), and
$\rho(v) = \psi(v) - \lfloor v \rfloor$ (`rho`), where $\mu$ is the Möbius function and $\Lambda$
is the von Mangoldt function. For every real $x \ge 1$ and $y > 0$,
$$-N(x) - 1 = \sum_{k \le y} (\Lambda(k) - 1) M(x/k) + \sum_{n \le x/y} \mu(n) \rho(x/n)
  - M(x/y)\rho(y) - \sum_{n \le x/y} \mu(n)(\lfloor x/n \rfloor - \lfloor y \rfloor)
  - \lfloor y \rfloor M(x/y).$$

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Lemma 3, eq. (3.4). -/
public theorem el_marraki_lemma3 {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y) :
    -N x - 1 =
      (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k)) +
      (∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j)) -
      rho y * M (x / y) := by
  have hhyp := dirichlet_hyperbola (fun j => (μ j : ℝ)) (fun k => Λ k - 1) hx hy
  have hG : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k - 1) = rho t := by
    intro t
    rw [Finset.sum_sub_distrib, ← psi_eq_sum_Icc_one, Finset.sum_const, Nat.card_Icc]
    simp [rho]
  have hLHS : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, (μ d : ℝ) * (Λ (n / d) - 1) =
      -N x - 1 := by
    have hinner : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ d ∈ n.divisors, (μ d : ℝ) * (Λ (n / d) - 1) =
          -(μ n : ℝ) * Real.log n - (if n = 1 then 1 else 0) := by
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1
      have hsplit : ∑ d ∈ n.divisors, (μ d : ℝ) * (Λ (n / d) - 1) =
          (∑ d ∈ n.divisors, (μ d : ℝ) * Λ (n / d)) - ∑ d ∈ n.divisors, (μ d : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hsplit, sum_moebius_mul_vonMangoldt n]
      have hdiv : ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
        by_cases hn1 : n = 1
        · subst hn1; simp
        · simp only [hn1, ↓reduceIte]
          have hZ : ∑ d ∈ n.divisors, (μ d : ℤ) = 0 := by
            have h := congr_arg (fun g : ArithmeticFunction ℤ => g n)
              ArithmeticFunction.moebius_mul_coe_zeta
            simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hn1, ↓reduceIte,
              ArithmeticFunction.natCoe_apply] at h
            rw [← h, Nat.sum_divisorsAntidiagonal
              (fun d e => (μ d : ℤ) * ((ArithmeticFunction.zeta e : ℕ) : ℤ))]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdiv0 : n / d ≠ 0 :=
              Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero hn0 (Nat.dvd_of_mem_divisors hd),
                Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)⟩
            simp [ArithmeticFunction.zeta_apply, hdiv0]
          exact_mod_cast hZ
      rw [hdiv]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊x⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)⟩
    have hsum1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if n = 1 then (1 : ℝ) else 0) = 1 := by
      simp [h1mem]
    have hsumN : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(μ n : ℝ) * Real.log n = -N x := by
      unfold N; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsumN, hsum1]
  rw [hLHS] at hhyp
  simp_rw [hG] at hhyp
  change -N x - 1 =
      (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k)) +
      (∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j)) -
      M (x / y) * rho y at hhyp
  linarith

/-! ### Part 2: General Stieltjes partial summation and Equation (3.5) -/

private lemma partial_summation_Ioc (a : ℕ → ℝ) (F w : ℝ → ℝ) {C x : ℝ}
    (hC0 : 0 < C) (hCx : C ≤ x)
    (hderiv : ∀ u ∈ Set.Icc C x, HasDerivAt F (w u) u)
    (hcont : ContinuousOn w (Set.Icc C x)) :
    ∫ u in Set.Ioc C x, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * w u =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * F x -
      (∑ n ∈ Finset.Icc 1 ⌊C⌋₊, a n) * F C -
      ∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊, a n * F n := by
  have hx0 : 0 < x := lt_of_lt_of_le hC0 hCx
  have hint_w : IntegrableOn w (Set.Ioc C x) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpointwise : ∀ u ∈ Set.Ioc C x,
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * w u =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Set.Ici (n : ℝ)).indicator (fun t => a n * w t) u := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hu.2)
    rw [Finset.sum_mul, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn_le : (n : ℝ) ≤ u := (Nat.le_floor_iff hu0).mp (Finset.mem_Icc.mp hn).2
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hn_le)]
    · intro n hn hnot
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hgt : ¬ n ≤ ⌊u⌋₊ := fun hle => hnot (Finset.mem_Icc.mpr ⟨h1, hle⟩)
      push Not at hgt
      have hult : u < (n : ℝ) := (Nat.floor_lt hu0).mp hgt
      have hnotmem : u ∉ Set.Ici (n : ℝ) := by simp [Set.mem_Ici, not_le.mpr hult]
      rw [Set.indicator_of_notMem hnotmem]
  rw [setIntegral_congr_fun measurableSet_Ioc hpointwise]
  rw [integral_finsetSum]
  swap
  · intro n _
    exact (hint_w.const_mul (a n)).indicator measurableSet_Ici
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ∫ u in Set.Ioc C x, (Set.Ici (n : ℝ)).indicator (fun t => a n * w t) u =
        if n ≤ ⌊C⌋₊ then a n * (F x - F C) else a n * (F x - F n) := by
    intro n hn
    rw [setIntegral_indicator measurableSet_Ici]
    by_cases hnC : n ≤ ⌊C⌋₊
    · simp only [hnC, ↓reduceIte]
      have hnr : (n : ℝ) ≤ C := (Nat.le_floor_iff hC0.le).mp hnC
      have hinter : Set.Ioc C x ∩ Set.Ici (n : ℝ) = Set.Ioc C x := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
        exact ⟨fun h => h.1, fun h => ⟨h, hnr.trans h.1.le⟩⟩
      rw [hinter, integral_const_mul, ← intervalIntegral.integral_of_le hCx]
      have hder : ∀ u ∈ Set.uIcc C x, HasDerivAt F (w u) u := by
        intro u hu; rw [Set.uIcc_of_le hCx] at hu; exact hderiv u hu
      have hint_i : IntervalIntegrable w volume C x := by
        refine (hcont.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hCx]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_i]
    · simp only [hnC, ↓reduceIte]
      push Not at hnC
      have hCn : C < (n : ℝ) := (Nat.floor_lt hC0.le).mp hnC
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hn).2
      have hinter : Set.Ioc C x ∩ Set.Ici (n : ℝ) = Set.Icc (n : ℝ) x := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_lt_of_le hCn h.1, h.2⟩, h.1⟩⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, integral_const_mul,
          ← intervalIntegral.integral_of_le hnx]
      have hsub_cc : Set.Icc (n : ℝ) x ⊆ Set.Icc C x :=
        fun u hu => ⟨hCn.le.trans hu.1, hu.2⟩
      have hder : ∀ u ∈ Set.uIcc (n : ℝ) x, HasDerivAt F (w u) u := by
        intro u hu; rw [Set.uIcc_of_le hnx] at hu; exact hderiv u (hsub_cc hu)
      have hint_i : IntervalIntegrable w volume (n : ℝ) x := by
        refine ((hcont.mono hsub_cc).mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hnx]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_i]
  rw [Finset.sum_congr rfl hterm]
  have hC_le_x : ⌊C⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hCx
  have hsplit_set : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊C⌋₊ ∪ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊C⌋₊) (Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit_set, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Finset.Icc 1 ⌊C⌋₊,
      (if n ≤ ⌊C⌋₊ then a n * (F x - F C) else a n * (F x - F n)) =
      (∑ n ∈ Finset.Icc 1 ⌊C⌋₊, a n) * F x - (∑ n ∈ Finset.Icc 1 ⌊C⌋₊, a n) * F C := by
    have hcongr : ∑ n ∈ Finset.Icc 1 ⌊C⌋₊,
        (if n ≤ ⌊C⌋₊ then a n * (F x - F C) else a n * (F x - F n)) =
        ∑ n ∈ Finset.Icc 1 ⌊C⌋₊, a n * (F x - F C) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [(Finset.mem_Icc.mp hn).2, ↓reduceIte]
    rw [hcongr, ← Finset.sum_mul]; ring
  have hright : ∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊,
      (if n ≤ ⌊C⌋₊ then a n * (F x - F C) else a n * (F x - F n)) =
      (∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊, a n) * F x -
        ∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊, a n * F n := by
    have hcongr : ∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊,
        (if n ≤ ⌊C⌋₊ then a n * (F x - F C) else a n * (F x - F n)) =
        ∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊, (a n * F x - a n * F n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hgt : ¬ n ≤ ⌊C⌋₊ := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [hgt, ↓reduceIte]; ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hfull : (∑ n ∈ Finset.Icc 1 ⌊C⌋₊, a n) * F x + (∑ n ∈ Finset.Icc (⌊C⌋₊ +
    1) ⌊x⌋₊, a n) * F x =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * F x := by
    rw [← add_mul, ← Finset.sum_union hdisj, ← hsplit_set]
  rw [hleft, hright, ← hsplit_set]
  linarith

/-- **Partial-summation recovery of $M(x)$ from $N(x)$.** Let
$M(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n)$ (`M`) and
$N(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n) \log n$ (`N`). For all real numbers
$1 < C \le x$,
$$M(x) = M(C) - \frac{N(C)}{\log C} + \frac{N(x)}{\log x} +
  \int_C^x \frac{N(u)}{u (\log u)^2}\,du.$$

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), eq. (3.5). -/
public theorem el_marraki_eq35 {C x : ℝ} (hC : 1 < C) (hCx : C ≤ x) :
    M x = M C - N C / Real.log C + N x / Real.log x +
      ∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2) := by
  have hC0 : 0 < C := by linarith
  have hderiv : ∀ u ∈ Set.Icc C x,
      HasDerivAt (fun t : ℝ => -(1 / Real.log t)) (1 / (u * (Real.log u) ^ 2)) u := by
    intro u hu
    have hu1 : 1 < u := lt_of_lt_of_le hC hu.1
    have hu0 : u ≠ 0 := by linarith
    have hlog0 : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have hneg := ((Real.hasDerivAt_log hu0).inv hlog0).neg
    convert hneg using 1
    · funext t; simp [one_div]
    · field_simp
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (Real.log u) ^ 2)) (Set.Icc C x) := by
    intro u hu
    have hu1 : 1 < u := lt_of_lt_of_le hC hu.1
    have hu0 : 0 < u := by linarith
    have hlogpos : 0 < Real.log u := Real.log_pos hu1
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hu0.ne').pow 2))
      (mul_pos hu0 (sq_pos_of_pos hlogpos)).ne').continuousWithinAt
  have hps := partial_summation_Ioc (fun n => (μ n : ℝ) * Real.log n)
    (fun t => -(1 / Real.log t)) (fun u => 1 / (u * (Real.log u) ^ 2)) hC0 hCx hderiv hcont
  have hint_eq : ∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2) =
      ∫ u in Set.Ioc C x, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (μ n : ℝ) * Real.log n) *
        (1 / (u * (Real.log u) ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    unfold N; ring
  rw [hint_eq, hps]
  have htail : ∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊,
      ((μ n : ℝ) * Real.log n) * -(1 / Real.log n) = -(M x - M C) := by
    have hterm : ∀ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊,
        ((μ n : ℝ) * Real.log n) * -(1 / Real.log n) = -(μ n : ℝ) := by
      intro n hn
      have hn_lo : ⌊C⌋₊ + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hCn : C < (n : ℝ) := (Nat.floor_lt hC0.le).mp (by omega)
      have hlogn : Real.log n ≠ 0 := (Real.log_pos (lt_trans hC hCn)).ne'
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hC_le_x : ⌊C⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hCx
    have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊C⌋₊ ∪ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊C⌋₊) (Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hMsplit : M x = M C + ∑ n ∈ Finset.Icc (⌊C⌋₊ + 1) ⌊x⌋₊, (μ n : ℝ) := by
      unfold M; rw [hsplit, Finset.sum_union hdisj]
    linarith
  rw [htail]
  change M x = M C - N C / Real.log C + N x / Real.log x +
    (N x * -(1 / Real.log x) - N C * -(1 / Real.log C) - -(M x - M C))
  ring

/-! ### Part 3: El Marraki Lemma 1 (`∑_{n ≤ x} |μ(n)| / n < (6 / π^2) log x + 1.166` for `x ≥
1600`) -/

private lemma abs_moebius_eq_sum_sq_dvd {n : ℕ} (hn : 1 ≤ n) :
    |(μ n : ℝ)| = ∑ d ∈ Finset.Icc 1 n, if d * d ∣ n then (μ d : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  let k : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hk_pos : 0 < k := by
    refine Finset.prod_pos fun p hp => ?_
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hk0 : k ≠ 0 := hk_pos.ne'
  have hk_fact : ∀ p : ℕ, k.factorization p = n.factorization p / 2 := by
    intro p
    have hprod_fact : (∏ q ∈ n.primeFactors, q ^ (n.factorization q / 2)).factorization =
        ∑ q ∈ n.primeFactors, (q ^ (n.factorization q / 2)).factorization := by
      refine Nat.factorization_prod fun q hq => ?_
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    change (∏ q ∈ n.primeFactors, q ^ (n.factorization q / 2)).factorization p = _
    rw [hprod_fact, Finsupp.finsetSum_apply]
    by_cases hp : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
      · intro q hq hqp
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne hqp.symm,
            mul_zero]
      · intro hnot; exact absurd hp hnot
    · rw [Finset.sum_eq_zero]
      · have hzero : n.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        rw [hzero]; simp
      · intro q hq
        have hqp : q ≠ p := fun h => hp (h ▸ hq)
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne hqp.symm,
            mul_zero]
  have hdvd_iff : ∀ d : ℕ, 1 ≤ d → (d * d ∣ n ↔ d ∣ k) := by
    intro d hd
    have hd0 : d ≠ 0 := by omega
    rw [← sq, ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hn0,
        ← Nat.factorization_le_iff_dvd hd0 hk0]
    constructor
    · intro h p
      have hp := h p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
      rw [hk_fact p]
      omega
    · intro h p
      have hp := h p
      rw [hk_fact p] at hp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
  have hk_le_n : k ≤ n := by
    have hk_dvd_n : k ∣ n := by
      have hsq : k * k ∣ n := (hdvd_iff k hk_pos).mpr dvd_rfl
      exact (dvd_mul_right k k).trans hsq
    exact Nat.le_of_dvd (by omega) hk_dvd_n
  have hsum_eq : (∑ d ∈ Finset.Icc 1 n, if d * d ∣ n then (μ d : ℝ) else 0) =
      ∑ d ∈ k.divisors, (μ d : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hsq⟩
      exact ⟨(hdvd_iff d hd1).mp hsq, hk0⟩
    · rintro ⟨hdk, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk hk_pos
      exact ⟨⟨hd1, (Nat.le_of_dvd hk_pos hdk).trans hk_le_n⟩, (hdvd_iff d hd1).mpr hdk⟩
  rw [hsum_eq]
  have hdiv_sum : ∑ d ∈ k.divisors, (μ d : ℝ) = if k = 1 then 1 else 0 := by
    by_cases hk1 : k = 1
    · rw [hk1]; simp
    · simp only [hk1, ↓reduceIte]
      have hZ : ∑ d ∈ k.divisors, (μ d : ℤ) = 0 := by
        have h := congr_arg (fun g : ArithmeticFunction ℤ => g k)
          ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hk1, ↓reduceIte,
          ArithmeticFunction.natCoe_apply] at h
        rw [← h, Nat.sum_divisorsAntidiagonal
          (fun d e => (μ d : ℤ) * ((ArithmeticFunction.zeta e : ℕ) : ℤ))]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdiv0 : k / d ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero hk0 (Nat.dvd_of_mem_divisors hd),
            Nat.le_of_dvd hk_pos (Nat.dvd_of_mem_divisors hd)⟩
        simp [ArithmeticFunction.zeta_apply, hdiv0]
      exact_mod_cast hZ
  rw [hdiv_sum]
  have hsqf_iff : Squarefree n ↔ k = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one hn0]
    constructor
    · intro hle
      refine Nat.eq_of_factorization_eq hk0 one_ne_zero fun p => ?_
      rw [hk_fact p, Nat.factorization_one, Finsupp.zero_apply]
      have := hle p; omega
    · intro hk1 p
      have h0 : n.factorization p / 2 = 0 := by
        rw [← hk_fact p, hk1, Nat.factorization_one, Finsupp.zero_apply]
      omega
  by_cases hsqf : Squarefree n
  · simp only [hsqf_iff.mp hsqf, ↓reduceIte]
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp only [mt hsqf_iff.mpr hsqf, ↓reduceIte]
    have hμ0 : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [hsqf]
    simp [hμ0]

private lemma Q_eq_sum_floor_div_sq {x : ℝ} (hx : 1 ≤ x) :
    Q x = ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (μ d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  unfold Q
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)| =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
        if d * d ∣ n then (μ d : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
    rw [abs_moebius_eq_sum_sq_dvd hn1]
    have hsub1 : ∀ d ∈ Finset.Icc 1 n, (if d * d ∣ n then (μ d : ℝ) else 0) ≠ 0 →
        d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro d hd hne
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hsq : d * d ∣ n := by by_contra h; simp [h] at hne
      have hd2_le : ((d : ℝ) ^ 2) ≤ x := by
        have hle : d * d ≤ n := Nat.le_of_dvd (by omega) hsq
        have hle' : ((d * d : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (hle.trans hnx)).trans (Nat.floor_le hx0)
        push_cast at hle'; nlinarith
      have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg d)]
        exact Real.sqrt_le_sqrt hd2_le
      exact Finset.mem_Icc.mpr ⟨hd1, (Nat.le_floor_iff (Real.sqrt_nonneg x)).mpr hd_le_sqrt⟩
    have hsub2 : ∀ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (if d * d ∣ n then (μ d : ℝ) else 0) ≠ 0 →
        d ∈ Finset.Icc 1 n := by
      intro d hd hne
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hsq : d * d ∣ n := by by_contra h; simp [h] at hne
      have hdn : d ≤ n := (Nat.le_mul_self d).trans (Nat.le_of_dvd (by omega) hsq)
      exact Finset.mem_Icc.mpr ⟨hd1, hdn⟩
    exact Finset.sum_congr_of_eq_on_inter
      (fun d hd hnot => by by_contra hne; exact hnot (hsub1 d hd hne))
      (fun d hd hnot => by by_contra hne; exact hnot (hsub2 d hd hne))
      (fun _ _ _ => rfl)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd2_pos : 0 < d * d := Nat.mul_pos hd1 hd1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d * d ∣ n)).card = ⌊x / (d : ℝ) ^ 2⌋₊ := by
    have hbij : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d * d ∣ n)).card =
        (Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊).card := by
      refine Finset.card_bij (fun n _ => n / (d * d)) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        have hpos : 1 ≤ n / (d * d) := Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd2_pos
        have hle_r : ((n / (d * d) : ℕ) : ℝ) ≤ x / (d : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hmul : (n / (d * d)) * (d * d) = n := Nat.div_mul_cancel hn.2
          have hnr : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le hx0)
          have hmul_r : ((n / (d * d) : ℕ) : ℝ) * (d : ℝ) ^ 2 = (n : ℝ) := by
            have : ((n / (d * d) * (d * d) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
            push_cast at this; linarith
          linarith
        exact ⟨hpos, (Nat.le_floor_iff (by positivity)).mpr hle_r⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter] at hn₁ hn₂
        rw [← Nat.div_mul_cancel hn₁.2, ← Nat.div_mul_cancel hn₂.2, heq]
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hmr : (m : ℝ) ≤ x / (d : ℝ) ^ 2 := (Nat.le_floor_iff (by positivity)).mp hm.2
        have hm_d2 : ((m * (d * d) : ℕ) : ℝ) ≤ x := by
          push_cast
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mp hmr
          linarith
        refine ⟨m * (d * d), ?_, Nat.mul_div_cancel m hd2_pos⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hm.1 hd2_pos, (Nat.le_floor_iff hx0).mpr hm_d2⟩, dvd_mul_left _ _⟩
    rw [hbij, Nat.card_Icc]; omega
  exact_mod_cast hcard

private lemma hasSum_moebius_div_sq :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else (μ n : ℝ) / (n : ℝ) ^ 2)
      (6 / Real.pi ^ 2) := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at hprod
  have hpi0 : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hL : LSeries (fun n => (μ n : ℂ)) 2 = (6 / Real.pi ^ 2 : ℝ) := by
    have h1 : LSeries (fun n => (μ n : ℂ)) 2 = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    rw [h1]
    push_cast
    field_simp
  have hsumC : HasSum (LSeries.term (fun n => (μ n : ℂ)) 2) ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [← hL]
    exact (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hsumR := Complex.hasSum_re hsumC
  simp only [Complex.ofReal_re] at hsumR
  refine hsumR.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term]
  · simp only [hn0, ↓reduceIte, LSeries.term]
    have hpow : (n : ℂ) ^ (2 : ℂ) = ((n : ℝ) ^ 2 : ℂ) := by norm_cast
    rw [hpow]
    have hcast : ((μ n : ℂ) / ((n : ℝ) ^ 2 : ℂ)) = (((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]

private lemma sum_inv_sq_tail_le (K : ℕ) (hK : 1 ≤ K) :
    ∑' n : ℕ, (1 : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun m => ?_
  have htele : ∑ n ∈ Finset.range m,
      ((1 : ℝ) / ((n + K : ℕ) : ℝ) - (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ)) =
      1 / (K : ℝ) - 1 / ((m + K : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : r + K + 1 = r + 1 + K := by omega
      rw [h1]; ring
  have hle : ∑ n ∈ Finset.range m, (1 : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.range m, ((1 : ℝ) / ((n + K : ℕ) : ℝ) - (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hpos1 : (0 : ℝ) < (n + K : ℕ) := by exact_mod_cast (by omega : 0 < n + K)
    have hpos2 : (0 : ℝ) < (n + K + 1 : ℕ) := by positivity
    have hsub : (1 : ℝ) / ((n + K : ℕ) : ℝ) - (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ) =
        1 / (((n + K : ℕ) : ℝ) * ((n + K + 1 : ℕ) : ℝ)) := by
      have hcast : ((n + K + 1 : ℕ) : ℝ) = ((n + K : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; field_simp; ring
    rw [hsub]
    have hmul_le : ((n + K : ℕ) : ℝ) * ((n + K + 1 : ℕ) : ℝ) ≤ ((n + (K + 1) : ℕ) : ℝ) ^ 2 := by
      have hnat : (n + K) * (n + K + 1) ≤ (n + (K + 1)) * (n + (K + 1)) := by nlinarith
      have hr : (((n + K) * (n + K + 1) : ℕ) : ℝ) ≤ (((n + (K + 1)) * (n + (K + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr ⊢; rw [sq]; linarith
    exact one_div_le_one_div_of_le (by positivity) hmul_le
  have hm_nn : (0 : ℝ) ≤ 1 / ((m + K : ℕ) : ℝ) := by positivity
  linarith

private lemma abs_Q_sub_main_le {x : ℝ} (hx : 1600 ≤ x) :
    |Q x - (6 / Real.pi ^ 2) * x| ≤ 2.03 * Real.sqrt x := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set K : ℕ := ⌊Real.sqrt x⌋₊
  have hsqrt40 : 40 ≤ Real.sqrt x := by
    have : (40 : ℝ) = Real.sqrt 1600 := by
      rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; exact Real.sqrt_le_sqrt hx
  have hK40 : 40 ≤ K := (Nat.le_floor_iff (by positivity)).mpr hsqrt40
  have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hK_gt : Real.sqrt x - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt x)]
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else (μ n : ℝ) / (n : ℝ) ^ 2
  have hf_sum : HasSum f (6 / Real.pi ^ 2) := hasSum_moebius_div_sq
  have hrange : ∑ n ∈ Finset.range (K + 1), f n =
      ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp only [f, ↓reduceIte, add_zero]
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro d hd; simp only [Finset.mem_coe, Finset.mem_Icc] at hd
      exact ⟨d - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
    · intro k _; simp
  have htail_hasSum : HasSum (fun n : ℕ => f (n + (K + 1)))
      (6 / Real.pi ^ 2 - ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2) := by
    rw [← hrange]
    exact (hasSum_nat_add_iff' (K + 1)).mpr hf_sum
  have hsplit : ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2 +
      ∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
    have hfun : (fun n : ℕ => f (n + (K + 1))) =
        (fun n : ℕ => (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2) := by
      funext n; simp [f]
    rw [hfun] at htail_hasSum
    linarith [htail_hasSum.tsum_eq]
  have hQdiff : Q x - (6 / Real.pi ^ 2) * x =
      (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)) -
      x * ∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2 := by
    rw [Q_eq_sum_floor_div_sq hx1, ← hsplit]
    have hmain : (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2) * x =
        ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * (x / (d : ℝ) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hdiff_sum : (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ)) -
        (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * (x / (d : ℝ) ^ 2)) =
        ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    linarith
  have hpart1 : |∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)| ≤
      (K : ℝ) := by
    calc |∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)|
        ≤ ∑ d ∈ Finset.Icc 1 K, |(μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          have hμ := abs_moebius_le_one d
          have hfr : |(⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 := by
            rw [abs_le]
            constructor
            · linarith [Nat.lt_floor_add_one (x / (d : ℝ) ^ 2)]
            · linarith [Nat.floor_le (by positivity : 0 ≤ x / (d : ℝ) ^ 2)]
          nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)]
      _ = (K : ℝ) := by simp
  have hpart2 : |∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2| ≤ 1 / (K : ℝ) := by
    have hsumm_all : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp [one_div]
    have hsumm_abs : Summable (fun n : ℕ => (1 : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (K + 1)).mpr hsumm_all
    have hnorm_le : ∀ n : ℕ, ‖(μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2‖ ≤
        (1 : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2 := by
      intro n
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤
        ((n + (K + 1) : ℕ) : ℝ) from Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (abs_moebius_le_one _) (sq_nonneg _)
    have hsumm_norm : Summable (fun n : ℕ => ‖(μ (n + (K + 1)) : ℝ) / ((n + (K +
      1) : ℕ) : ℝ) ^ 2‖) :=
      hsumm_abs.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
    calc |∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2|
        = ‖∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖(μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2 :=
          hsumm_norm.tsum_le_tsum hnorm_le hsumm_abs
      _ ≤ 1 / (K : ℝ) := sum_inv_sq_tail_le K hK1
  have hxK : x / (K : ℝ) ≤ (40 / 39 : ℝ) * Real.sqrt x := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [div_le_iff₀ hKpos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h1 : (39 / 40 : ℝ) * Real.sqrt x ≤ (K : ℝ) := by linarith
    nlinarith
  have htri : |Q x - (6 / Real.pi ^ 2) * x| ≤ (K : ℝ) + x / (K : ℝ) := by
    rw [hQdiff]
    calc |(∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)) -
            x * ∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2|
        ≤ |∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)| +
            |x * ∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2| := abs_sub _ _
      _ = |∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)| +
            x * |∑' n : ℕ, (μ (n + (K + 1)) : ℝ) / ((n + (K + 1) : ℕ) : ℝ) ^ 2| := by
          rw [abs_mul, abs_of_pos hx0]
      _ ≤ (K : ℝ) + x * (1 / (K : ℝ)) := by nlinarith
      _ = (K : ℝ) + x / (K : ℝ) := by ring
  linarith

/-! #### Kernel-verified squarefree constants at `C = 1600` -/

private def primesLt41 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def isSqfFast (n : ℕ) : Bool :=
  primesLt41.all fun p => n % (p * p) != 0

private lemma isSqfFast_iff {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 1600) :
    isSqfFast n = true ↔ Squarefree n := by
  have hprimes : ∀ p ∈ primesLt41, p.Prime := by decide +kernel
  have hcov : ∀ p : ℕ, p < 41 → p.Prime → p ∈ primesLt41 := by
    intro p hp41 hp
    have : ∀ k ∈ List.range 41, k.Prime → k ∈ primesLt41 := by decide +kernel
    exact this p (List.mem_range.mpr hp41) hp
  simp only [isSqfFast, List.all_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp41 : p < 41 := by
      have hle : p * p ≤ n := Nat.le_of_dvd (by omega) hpp
      nlinarith
    have hmem := hcov p hp41 hp
    exact h p hmem (Nat.mod_eq_zero_of_dvd hpp)
  · intro hsqf p hp hmod
    have hpp : p * p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    exact (hprimes p hp).ne_one (Nat.isUnit_iff.mp (hsqf p hpp))

private def countSqf (N : ℕ) : ℕ :=
  (List.range N).foldl (fun acc i => acc + if isSqfFast (i + 1) then 1 else 0) 0

private def sumSqfInvCeil (N : ℕ) : ℕ :=
  (List.range N).foldl (fun acc i =>
    acc + if isSqfFast (i + 1) then (1000000000 + i) / (i + 1) else 0) 0

private lemma countSqf_1600 : countSqf 1600 = 977 := by decide +kernel
private lemma sumSqfInvCeil_1600 : sumSqfInvCeil 1600 = 5531192390 := by decide +kernel

private lemma foldl_add_range (g : ℕ → ℕ) (N init : ℕ) :
    (List.range N).foldl (fun acc i => acc + g i) init = init + ∑ i ∈ Finset.range N, g i := by
  induction N generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ]
    omega

private lemma countSqf_eq_sum (N : ℕ) :
    countSqf N = ∑ i ∈ Finset.range N, if isSqfFast (i + 1) then 1 else 0 := by
  unfold countSqf
  rw [foldl_add_range, zero_add]

private lemma sumSqfInvCeil_eq_sum (N : ℕ) :
    sumSqfInvCeil N =
      ∑ i ∈ Finset.range N, if isSqfFast (i + 1) then (1000000000 + i) / (i + 1) else 0 := by
  unfold sumSqfInvCeil
  rw [foldl_add_range, zero_add]

private lemma Q_1600_eq : Q 1600 = 977 := by
  have hfloor : ⌊(1600 : ℝ)⌋₊ = 1600 := by norm_num
  unfold Q; rw [hfloor]
  have hsum : ∑ n ∈ Finset.Icc 1 1600, |(μ n : ℝ)| =
      ((∑ i ∈ Finset.range 1600, if isSqfFast (i + 1) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast
    refine (Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_).symm
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro n hn; simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨n - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hiff := isSqfFast_iff (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 1600)
      by_cases hf : isSqfFast (i + 1) = true
      · simp only [hf, ↓reduceIte]
        rw [ArithmeticFunction.moebius_apply_of_squarefree (hiff.mp hf)]
        push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
      · simp only [hf]
        have hnsq : ¬ Squarefree (i + 1) := mt hiff.mpr hf
        have hμ0 : μ (i + 1) = 0 := by unfold ArithmeticFunction.moebius; simp [hnsq]
        simp [hμ0]
  rw [hsum, ← countSqf_eq_sum 1600, countSqf_1600]
  norm_num

private lemma sum_abs_moebius_div_1600_le :
    ∑ n ∈ Finset.Icc (1 : ℕ) 1600, |(μ n : ℝ)| / (n : ℝ) ≤ 5531192390 / (10 ^ 9 : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc (1 : ℕ) 1600, |(μ n : ℝ)| / (n : ℝ) =
      ∑ i ∈ Finset.range 1600,
        if isSqfFast (i + 1) then (1 : ℝ) / ((i + 1 : ℕ) : ℝ) else 0 := by
    refine (Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_).symm
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro n hn; simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨n - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hiff := isSqfFast_iff (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 1600)
      by_cases hf : isSqfFast (i + 1) = true
      · simp only [hf, ↓reduceIte]
        rw [ArithmeticFunction.moebius_apply_of_squarefree (hiff.mp hf)]
        push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
      · simp only [hf]
        have hnsq : ¬ Squarefree (i + 1) := mt hiff.mpr hf
        have hμ0 : μ (i + 1) = 0 := by unfold ArithmeticFunction.moebius; simp [hnsq]
        simp [hμ0]
  rw [h1]
  have hle : ∑ i ∈ Finset.range 1600,
        (if isSqfFast (i + 1) then (1 : ℝ) / ((i + 1 : ℕ) : ℝ) else 0) ≤
      ∑ i ∈ Finset.range 1600,
        ((if isSqfFast (i + 1) then (1000000000 + i) / (i + 1) else 0 : ℕ) : ℝ) / (10 ^ 9 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hf : isSqfFast (i + 1) = true
    · simp only [hf, ↓reduceIte]
      have hpos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
      rw [div_le_div_iff₀ hpos (by positivity)]
      have hnat : 1000000000 ≤ ((1000000000 + i) / (i + 1)) * (i + 1) := by
        have hdm := Nat.div_add_mod (1000000000 + i) (i + 1)
        have hlt := Nat.mod_lt (1000000000 + i) (by omega : 0 < i + 1)
        nlinarith
      have hreal : (1000000000 : ℝ) ≤ (((1000000000 + i) / (i + 1) : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) :=
        by
        exact_mod_cast hnat
      linarith
    · simp [hf]
  calc ∑ i ∈ Finset.range 1600, (if isSqfFast (i + 1) then (1 : ℝ) / ((i + 1 : ℕ) : ℝ) else 0)
      ≤ (∑ i ∈ Finset.range 1600,
          ((if isSqfFast (i + 1) then (1000000000 + i) / (i +
            1) else 0 : ℕ) : ℝ)) / (10 ^ 9 : ℝ) := by
        rw [Finset.sum_div]; exact hle
    _ = ((sumSqfInvCeil 1600 : ℕ) : ℝ) / (10 ^ 9 : ℝ) := by
      rw [sumSqfInvCeil_eq_sum 1600]; push_cast; rfl
    _ = 5531192390 / (10 ^ 9 : ℝ) := by rw [sumSqfInvCeil_1600]; norm_num

private lemma log_one_add_ge_quad {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - (u - u ^ 2 / 2)
  have hder : ∀ u : ℝ, 0 < u → HasDerivAt g (1 / (1 + u) - (1 - u)) u := by
    intro u hu0
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have hcomp := (Real.hasDerivAt_log (by linarith : (1 + u) ≠ 0)).comp u hadd
      exact hcomp.congr_deriv (by simp [one_div])
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        have := (hasDerivAt_pow 2 u).div_const 2
        simpa [mul_comm] using this
      exact (hasDerivAt_id u).sub hp
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      intro u hu
      have hu0 : 0 ≤ u := Set.mem_Ici.mp hu
      have hcont : ContinuousAt (fun x : ℝ => Real.log (1 + x)) u :=
        (Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id)
      exact hcont.continuousWithinAt
    · intro u hu
      exact (hder u (by simpa [interior_Ici] using hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 < u := by simpa [interior_Ici] using hu
      rw [(hder u hu0).deriv]
      have hpos : 0 < 1 + u := by linarith
      rw [sub_nonneg, le_div_iff₀ hpos]
      nlinarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [g, add_zero, Real.log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  linarith

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let g : ℝ → ℝ := fun u => (u - u ^ 2 / 2 + u ^ 3 / 3) - Real.log (1 + u)
  have hder : ∀ u : ℝ, 0 < u → HasDerivAt g (1 - u + u ^ 2 - 1 / (1 + u)) u := by
    intro u hu0
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have hcomp := (Real.hasDerivAt_log (by linarith : (1 + u) ≠ 0)).comp u hadd
      exact hcomp.congr_deriv (by simp [one_div])
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) (1 - u + u ^ 2) u := by
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        simpa [mul_comm] using (hasDerivAt_pow 2 u).div_const 2
      have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
        have := (hasDerivAt_pow 3 u).div_const 3
        convert this using 1; ring
      exact ((hasDerivAt_id u).sub hp2).add hp3
    exact h2.sub h1
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) ?_
      intro u hu
      have hu0 : 0 ≤ u := Set.mem_Ici.mp hu
      have hcont : ContinuousAt (fun x : ℝ => Real.log (1 + x)) u :=
        (Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id)
      exact hcont.continuousWithinAt
    · intro u hu
      exact (hder u (by simpa [interior_Ici] using hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 < u := by simpa [interior_Ici] using hu
      rw [(hder u hu0).deriv]
      have hpos : 0 < 1 + u := by linarith
      rw [sub_nonneg, div_le_iff₀ hpos]
      nlinarith [sq_nonneg u]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [g, add_zero, Real.log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at h0
  linarith

private lemma log_1600_gt : 7.368 < Real.log 1600 := by
  have heq : (1600 : ℝ) = 2 ^ 10 * (1 + 1 / 4 : ℝ) ^ 2 := by norm_num
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  have h2 := Real.log_two_gt_d9
  have hq := log_one_add_ge_quad (by norm_num : (0 : ℝ) ≤ 1 / 4)
  push_cast
  linarith

/-- **Explicit upper bound for $\sum_{n \le x} |\mu(n)| / n$.** Let $\mu$ be the Möbius
function. For every real $x \ge 1600$,
$$\sum_{1 \le n \le \lfloor x \rfloor} \frac{|\mu(n)|}{n} < \frac{6}{\pi^2} \log x + 1.166.$$

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Lemma 1, eq. (2.1). -/
public theorem sum_abs_moebius_div_le {x : ℝ} (hx : 1600 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)| / n < (6 / Real.pi ^ 2) * Real.log x + 1.166 := by
  have hC0 : (0 : ℝ) < 1600 := by norm_num
  have hderiv : ∀ u ∈ Set.Icc (1600 : ℝ) x,
      HasDerivAt (fun t : ℝ => -(1 / t)) (1 / u ^ 2) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hneg := (hasDerivAt_inv hu0).neg
    convert hneg using 1
    · funext t; simp [one_div]
    · field_simp
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / u ^ 2) (Set.Icc (1600 : ℝ) x) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos
      hu0).ne').continuousWithinAt
  have hps := partial_summation_Ioc (fun n => |(μ n : ℝ)|)
    (fun t => -(1 / t)) (fun u => 1 / u ^ 2) hC0 hx hderiv hcont
  have hfloorC : ⌊(1600 : ℝ)⌋₊ = 1600 := by norm_num
  have hQdef : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, |(μ n : ℝ)| = Q t := fun _ => rfl
  have hid : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)| / n =
      (∑ n ∈ Finset.Icc (1 : ℕ) 1600, |(μ n : ℝ)| / (n : ℝ)) - Q 1600 / 1600 + Q x / x +
      ∫ u in Set.Ioc (1600 : ℝ) x, Q u / u ^ 2 := by
    have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 1600 ∪ Finset.Icc 1601 ⌊x⌋₊ := by
      have hle : 1600 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hx
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 1600) (Finset.Icc 1601 ⌊x⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hint_eq : ∫ u in Set.Ioc (1600 : ℝ) x, Q u / u ^ 2 =
        ∫ u in Set.Ioc (1600 : ℝ) x, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, |(μ n : ℝ)|) * (1 / u ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by rw [hQdef u]; ring
    have htail : ∑ n ∈ Finset.Icc (⌊(1600 : ℝ)⌋₊ + 1) ⌊x⌋₊, |(μ n : ℝ)| * -(1 / (n : ℝ)) =
        -(∑ n ∈ Finset.Icc 1601 ⌊x⌋₊, |(μ n : ℝ)| / (n : ℝ)) := by
      rw [hfloorC, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hint_eq, hps, htail, hQdef x, hQdef 1600, hsplit, Finset.sum_union hdisj]
    ring
  have hQ_meas : Measurable (fun u : ℝ => Q u) :=
    (measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k,
      |(μ n : ℝ)|)).comp measurable_natFloor
  have hQ_int : IntegrableOn (fun u : ℝ => Q u / u ^ 2) (Set.Ioc (1600 : ℝ) x) := by
    have hbound_int : IntegrableOn (fun u : ℝ => ((6 / Real.pi ^ 2) * u +
      2.03 * Real.sqrt u) / u ^ 2)
        (Set.Ioc (1600 : ℝ) x) := by
      refine (ContinuousOn.integrableOn_Icc (fun u hu => ?_)).mono_set Set.Ioc_subset_Icc_self
      have hu0 : 0 < u := by linarith [hu.1]
      exact (((continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt))).div
        (continuousAt_id.pow 2) (sq_pos_of_pos hu0).ne').continuousWithinAt
    refine hbound_int.mono' (hQ_meas.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu1600 : 1600 ≤ u := hu.1.le
    have hQ_nn : 0 ≤ Q u := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hQ_ub : Q u ≤ (6 / Real.pi ^ 2) * u + 2.03 * Real.sqrt u := by
      linarith [(abs_le.mp (abs_Q_sub_main_le hu1600)).2]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hQ_nn (sq_nonneg u))]
    exact div_le_div_of_nonneg_right hQ_ub (sq_nonneg u)
  have hub_int : IntegrableOn (fun u : ℝ => (6 / Real.pi ^ 2) * (1 / u) +
    2.03 * (u ^ (-(3 / 2 : ℝ))))
      (Set.Ioc (1600 : ℝ) x) := by
    refine (ContinuousOn.integrableOn_Icc (fun u hu => ?_)).mono_set Set.Ioc_subset_Icc_self
    have hu0 : 0 < u := by linarith [hu.1]
    exact ((continuousAt_const.mul (continuousAt_const.div continuousAt_id hu0.ne')).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const u _ (Or.inl
        hu0.ne')))).continuousWithinAt
  have hint_le : ∫ u in Set.Ioc (1600 : ℝ) x, Q u / u ^ 2 ≤
      ∫ u in Set.Ioc (1600 : ℝ) x, ((6 / Real.pi ^ 2) * (1 / u) + 2.03 * (u ^ (-(3 / 2 : ℝ)))) := by
    refine setIntegral_mono_on hQ_int hub_int measurableSet_Ioc fun u hu => ?_
    have hu1600 : 1600 ≤ u := hu.1.le
    have hu0 : 0 < u := by linarith
    have hQ_ub : Q u ≤ (6 / Real.pi ^ 2) * u + 2.03 * Real.sqrt u := by
      linarith [(abs_le.mp (abs_Q_sub_main_le hu1600)).2]
    have hpow_eq : Real.sqrt u / u ^ 2 = u ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, show u ^ 2 = u ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hu0]
      norm_num
    calc Q u / u ^ 2
        ≤ ((6 / Real.pi ^ 2) * u + 2.03 * Real.sqrt u) / u ^ 2 :=
          div_le_div_of_nonneg_right hQ_ub (sq_nonneg u)
      _ = (6 / Real.pi ^ 2) * (1 / u) + 2.03 * (Real.sqrt u / u ^ 2) := by field_simp
      _ = (6 / Real.pi ^ 2) * (1 / u) + 2.03 * u ^ (-(3 / 2 : ℝ)) := by rw [hpow_eq]
  have hint_eval : ∫ u in Set.Ioc (1600 : ℝ) x,
      ((6 / Real.pi ^ 2) * (1 / u) + 2.03 * u ^ (-(3 / 2 : ℝ))) =
      (6 / Real.pi ^ 2) * (Real.log x - Real.log 1600) +
        4.06 * (1 / 40 - 1 / Real.sqrt x) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hder : ∀ u ∈ Set.uIcc (1600 : ℝ) x,
        HasDerivAt (fun t : ℝ => (6 / Real.pi ^ 2) * Real.log t - 4.06 * t ^ (-(1 / 2 : ℝ)))
          ((6 / Real.pi ^ 2) * (1 / u) + 2.03 * u ^ (-(3 / 2 : ℝ))) u := by
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have h1 := (Real.hasDerivAt_log hu0.ne').const_mul (6 / Real.pi ^ 2)
      have h2 := (Real.hasDerivAt_rpow_const (Or.inl hu0.ne') (p := -(1 / 2 : ℝ))).const_mul 4.06
      convert h1.sub h2 using 1
      norm_num; ring
    have hint_iv : IntervalIntegrable
        (fun u : ℝ => (6 / Real.pi ^ 2) * (1 / u) + 2.03 * u ^ (-(3 / 2 : ℝ))) volume 1600 x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx]
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      exact ((continuousAt_const.mul (continuousAt_const.div continuousAt_id hu0.ne')).add
        (continuousAt_const.mul (Real.continuousAt_rpow_const u _ (Or.inl
          hu0.ne')))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_iv]
    have hx0 : 0 < x := by linarith
    have hpow_x : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
      rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
    have hpow_1600 : (1600 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 40 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1600), ← Real.sqrt_eq_rpow,
          show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
    rw [hpow_x, hpow_1600]; ring
  rw [hint_eval] at hint_le
  have hQx : Q x / x ≤ 6 / Real.pi ^ 2 + 2.03 / Real.sqrt x := by
    have hx0 : 0 < x := by linarith
    have hQ_ub : Q x ≤ (6 / Real.pi ^ 2) * x + 2.03 * Real.sqrt x := by
      linarith [(abs_le.mp (abs_Q_sub_main_le hx)).2]
    have hsq : Real.sqrt x / x = 1 / Real.sqrt x := by
      have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      rw [div_eq_div_iff hx0.ne' hs0, one_mul, Real.mul_self_sqrt hx0.le]
    calc Q x / x ≤ ((6 / Real.pi ^ 2) * x + 2.03 * Real.sqrt x) / x :=
          div_le_div_of_nonneg_right hQ_ub hx0.le
      _ = 6 / Real.pi ^ 2 + 2.03 * (Real.sqrt x / x) := by field_simp
      _ = 6 / Real.pi ^ 2 + 2.03 / Real.sqrt x := by rw [hsq]; ring
  have hpi_lo : (6 / Real.pi ^ 2) > 0.607926 := by
    have hlt := Real.pi_lt_d6
    have hpos : 0 < Real.pi ^ 2 := by positivity
    rw [gt_iff_lt, lt_div_iff₀ hpos]
    nlinarith [Real.pi_pos]
  have hpi_hi : (6 / Real.pi ^ 2) < 0.607928 := by
    have hgt := Real.pi_gt_d6
    have hpos : 0 < Real.pi ^ 2 := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos]
  have hlog1600 := log_1600_gt
  have hsqrt_pos : (0 : ℝ) < 1 / Real.sqrt x := by
    have : 0 < x := by linarith
    positivity
  have hQx' : Q x / x ≤ 6 / Real.pi ^ 2 + 2.03 * (1 / Real.sqrt x) := by
    have : 2.03 / Real.sqrt x = 2.03 * (1 / Real.sqrt x) := by ring
    linarith
  have hsum1600 := sum_abs_moebius_div_1600_le
  have hQ1600 := Q_1600_eq
  have hprod_lo : (6 / Real.pi ^ 2) * Real.log 1600 > 0.607926 * 7.368 := by nlinarith
  rw [mul_sub] at hint_le
  rw [hid, hQ1600]
  linarith

/-! ### Part 4: El Marraki Eq (3.1) (`∑_{k ≤ y} |Λ(k) - 1| / k < 2 log y - 2 log log y` for `y ≥
exp 20`) -/

/-- Weighted prime-power sum `T(u) = ∑_{1 ≤ k ≤ u} Λ(k) / k`. -/
private noncomputable def Tsum (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, Λ k / k

private lemma sum_log_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ ∑ m ∈ Finset.Icc 1 n, Real.log m := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hkpos.le
        have hrhs : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
          push_cast; field_simp; ring
        linarith
      push_cast at hmul ⊢
      linarith

private lemma sum_log_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, Real.log m ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hpos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((k + 1 : ℕ) : ℝ) * (Real.log k - Real.log ((k + 1 : ℕ) : ℝ)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hlog hk1pos.le
        have hrhs : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
          push_cast; field_simp; ring
        linarith
      push_cast at hmul ⊢
      linarith

private lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, Real.log m =
      ∑ k ∈ Finset.Icc 1 N, Λ k * ((N / k : ℕ) : ℝ) := by
  have h1 : ∑ m ∈ Finset.Icc 1 N, Real.log m =
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if k ∣ m then Λ k else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hkm, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hkm hm1, (Nat.le_of_dvd hm1 hkm).trans hmN⟩, hkm⟩
    · rintro ⟨_, hkm⟩
      exact ⟨hkm, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 N).filter (fun m => k ∣ m)).card = N / k := by
    have hbij : ((Finset.Icc 1 N).filter (fun m => k ∣ m)).card = (Finset.Icc 1 (N / k)).card := by
      refine Finset.card_bij (fun m _ => m / k) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hk1, Nat.div_le_div_right hm.1.2⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_filter] at hm₁ hm₂
        rw [← Nat.div_mul_cancel hm₁.2, ← Nat.div_mul_cancel hm₂.2, heq]
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        refine ⟨q * k, ?_, Nat.mul_div_cancel q hk1⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hq.1 hk1,
          (Nat.mul_le_mul_right k hq.2).trans (Nat.div_mul_le_self N k)⟩,
          dvd_mul_left k q⟩
    rw [hbij, Nat.card_Icc]; simp
  exact_mod_cast hcard

private lemma Tsum_ge_log_sub_one {u : ℝ} (hu : 1 ≤ u) :
    Real.log u - 1 < Tsum u := by
  set n : ℕ := ⌊u⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hu)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_le : ∑ m ∈ Finset.Icc 1 n, Real.log m ≤ (n : ℝ) * Tsum u := by
    rw [sum_log_eq_sum_vonMangoldt_mul_div, Tsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk0]
      exact_mod_cast Nat.div_mul_le_self n k
    have hΛ0 : 0 ≤ Λ k := ArithmeticFunction.vonMangoldt_nonneg
    calc Λ k * ((n / k : ℕ) : ℝ) ≤ Λ k * ((n : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv hΛ0
      _ = (n : ℝ) * (Λ k / (k : ℝ)) := by ring
  have hfact := sum_log_ge n hn1
  have hTn : Real.log n - 1 + 1 / (n : ℝ) ≤ Tsum u := by
    have hdiv := div_le_div_of_nonneg_right (hfact.trans hlog_le) hn0.le
    have hlhs : ((n : ℝ) * Real.log n - n + 1) / (n : ℝ) = Real.log n - 1 + 1 / (n : ℝ) := by
      field_simp
    have hrhs : ((n : ℝ) * Tsum u) / (n : ℝ) = Tsum u := by field_simp
    linarith
  have hu_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hlog_diff : Real.log u - Real.log n < 1 / (n : ℝ) := by
    rw [← Real.log_div (by linarith) hn0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) hn0)
    have h2 : u / (n : ℝ) - 1 < 1 / (n : ℝ) := by
      rw [div_sub_one hn0.ne', div_lt_div_iff_of_pos_right hn0]
      linarith
    linarith
  linarith

private lemma Tsum_le_chebyshev {u : ℝ} (hu : 1 ≤ u) :
    Tsum u ≤ Real.log u - 1 + Real.log 4 + (Real.log u + 1) / (⌊u⌋₊ : ℝ) +
      2 * Real.log u / Real.sqrt (⌊u⌋₊ : ℝ) := by
  set n : ℕ := ⌊u⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hu)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnu : (n : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hlog_nu : Real.log n ≤ Real.log u := Real.log_le_log hn0 hnu
  have hsum_ge : (n : ℝ) * Tsum u - Chebyshev.psi (n : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 n, Real.log m := by
    rw [sum_log_eq_sum_vonMangoldt_mul_div, Tsum, psi_eq_sum_Icc_one]
    have hfloor_n : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
    rw [hfloor_n, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hΛ0 : 0 ≤ Λ k := ArithmeticFunction.vonMangoldt_nonneg
    have hdiv_ge : (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod n k
      have hmod : n % k < k := Nat.mod_lt n hk1
      have h1 : (n : ℝ) < ((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by
        have hnat : n < (n / k) * k + k := by rw [mul_comm] at hdm; omega
        exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ hk0]
      linarith
    calc (n : ℝ) * (Λ k / (k : ℝ)) - Λ k
        = Λ k * ((n : ℝ) / (k : ℝ) - 1) := by ring
      _ ≤ Λ k * ((n / k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hdiv_ge hΛ0
  have hfact := sum_log_le n hn1
  have hpsi := Chebyshev.psi_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
  have hT_div : Tsum u ≤ Real.log n - 1 + (Real.log n + 1) / (n : ℝ) +
      Real.log 4 + 2 * Real.log n / Real.sqrt (n : ℝ) := by
    have hcomb : (n : ℝ) * Tsum u ≤
        ((n : ℝ) * Real.log n - n + Real.log n + 1) +
        (Real.log 4 * (n : ℝ) + 2 * Real.sqrt (n : ℝ) * Real.log n) := by linarith
    have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    have hrhs_mul : (n : ℝ) * (Real.log n - 1 + (Real.log n + 1) / (n : ℝ) +
        Real.log 4 + 2 * Real.log n / Real.sqrt (n : ℝ)) =
        ((n : ℝ) * Real.log n - n + Real.log n + 1) +
        (Real.log 4 * (n : ℝ) + 2 * Real.sqrt (n : ℝ) * Real.log n) := by
      have hterm_sq : (n : ℝ) * (2 * Real.log n / Real.sqrt (n : ℝ)) =
          2 * Real.sqrt (n : ℝ) * Real.log n := by
        calc (n : ℝ) * (2 * Real.log n / Real.sqrt (n : ℝ))
            = 2 * Real.log n * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)) := by
              rw [hsq]; ring
          _ = 2 * Real.sqrt (n : ℝ) * Real.log n := by field_simp
      have hterm_n : (n : ℝ) * ((Real.log n + 1) / (n : ℝ)) = Real.log n + 1 := by field_simp
      rw [mul_add, mul_add, mul_add, mul_sub, mul_one, hterm_n, hterm_sq]
      ring
    nlinarith
  have hdiv1 : (Real.log n + 1) / (n : ℝ) ≤ (Real.log u + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn0.le
  have hdiv2 : 2 * Real.log n / Real.sqrt (n : ℝ) ≤ 2 * Real.log u / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  linarith

private lemma harmonic_tail_le {N0 N : ℕ} (h1 : 1 ≤ N0) (hle : N0 ≤ N) :
    ∑ k ∈ Finset.Icc (N0 + 1) N, (1 : ℝ) / (k : ℝ) ≤ Real.log N - Real.log N0 := by
  have hstep : ∀ k ∈ Finset.Icc (N0 + 1) N,
      (1 : ℝ) / (k : ℝ) ≤ Real.log k - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      have : 0 < k - 1 := by omega
      positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hkm1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < k - 1 := by omega
      exact_mod_cast this.ne'
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [Real.log_div hkm1_ne hk_ne] at hlog
    have hsub : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast
      field_simp; ring
    linarith
  calc ∑ k ∈ Finset.Icc (N0 + 1) N, (1 : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc (N0 + 1) N, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = Real.log N - Real.log N0 := by
        have htele : ∀ r : ℕ,
            ∑ k ∈ Finset.Icc (N0 + 1) (N0 + r), (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) =
            Real.log ((N0 + r : ℕ) : ℝ) - Real.log N0 := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            rw [show N0 + (r + 1) = (N0 + r) + 1 by omega,
                Finset.sum_Icc_succ_top (by omega), ih]
            have hsub : N0 + r + 1 - 1 = N0 + r := by omega
            rw [hsub]; ring
        have := htele (N - N0)
        rw [show N0 + (N - N0) = N by omega] at this
        exact this

/-! #### Kernel-verified constants at `N0 = 3600` -/

private def primesLt61 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private def smallMinFac (k : ℕ) : ℕ :=
  match primesLt61.find? (fun p => k % p == 0) with
  | some p => p
  | none => k

private def isPowOfAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, 1 => true
  | fuel + 1, p, k => if k % p == 0 then isPowOfAux fuel p (k / p) else false

private def isOddPrimePowFast (k : ℕ) : Bool :=
  if k < 3 then false
  else
    let p := smallMinFac k
    p ≥ 3 && isPowOfAux 12 p k

private def harmCeil (N : ℕ) : ℕ :=
  (List.range N).foldl (fun acc i => acc + (1000000000 + i) / (i + 1)) 0

private def oddPPFloor (N : ℕ) : ℕ :=
  (List.range N).foldl (fun acc i =>
    acc + if isOddPrimePowFast (i + 1) then 1000000000 / (i + 1) else 0) 0

private lemma harmCeil_3600 : harmCeil 3600 = 8766045502 := by decide +kernel
private lemma oddPPFloor_3600 : oddPPFloor 3600 = 2134964564 := by decide +kernel

private lemma harmCeil_eq_sum (N : ℕ) :
    harmCeil N = ∑ i ∈ Finset.range N, (1000000000 + i) / (i + 1) := by
  unfold harmCeil; rw [foldl_add_range, zero_add]

private lemma oddPPFloor_eq_sum (N : ℕ) :
    oddPPFloor N =
      ∑ i ∈ Finset.range N, if isOddPrimePowFast (i + 1) then 1000000000 / (i + 1) else 0 := by
  unfold oddPPFloor; rw [foldl_add_range, zero_add]

private lemma isPowOfAux_sound : ∀ (fuel p k : ℕ), 2 ≤ p → 1 ≤ k →
    isPowOfAux fuel p k = true → ∃ m : ℕ, k = p ^ m
  | 0, _, _, _, _, h => by simp [isPowOfAux] at h
  | _ + 1, _, 1, _, _, _ => ⟨0, by simp⟩
  | fuel + 1, p, k + 2, hp, _, h => by
    simp only [isPowOfAux, beq_iff_eq] at h
    split_ifs at h with hmod
    have hpdvd : p ∣ k + 2 := Nat.dvd_of_mod_eq_zero hmod
    have hq1 : 1 ≤ (k + 2) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) (by omega)
    obtain ⟨m, hm⟩ := isPowOfAux_sound fuel p ((k + 2) / p) hp hq1 h
    refine ⟨m + 1, ?_⟩
    rw [pow_succ, ← hm, Nat.div_mul_cancel hpdvd]

private lemma isOddPrimePowFast_sound {k : ℕ} (hk : k ≤ 3600) (h : isOddPrimePowFast k = true) :
    3 ≤ k ∧ 1 ≤ Λ k := by
  unfold isOddPrimePowFast at h
  by_cases hk3 : k < 3
  · simp [hk3] at h
  · simp only [hk3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    push Not at hk3
    rcases h with ⟨hp3, hpow⟩
    set p := smallMinFac k
    have hp_prime : p.Prime := by
      cases hfind : primesLt61.find? (fun q => k % q == 0) with
      | some q =>
        have hmem : q ∈ primesLt61 := List.mem_of_find?_eq_some hfind
        have hprimes : ∀ r ∈ primesLt61, r.Prime := by decide +kernel
        have hqp : p = q := by simp [p, smallMinFac, hfind]
        rw [hqp]; exact hprimes q hmem
      | none =>
        have hkp : p = k := by simp [p, smallMinFac, hfind]
        rw [hkp]
        by_contra hnp
        have hmf_p : k.minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_sq : k.minFac * k.minFac ≤ k := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hmf_lt : k.minFac < 61 := by nlinarith
        have hcov : ∀ r ∈ List.range 61, r.Prime → r ∈ primesLt61 := by decide +kernel
        have hmem := hcov k.minFac (List.mem_range.mpr hmf_lt) hmf_p
        have hdiv : (k % k.minFac == 0) = true := by
          simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k)]
        have hsome := List.find?_eq_none.mp hfind k.minFac hmem
        exact hsome hdiv
    obtain ⟨m, hm⟩ := isPowOfAux_sound 12 p k (by omega) (by omega) hpow
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm; omega
    have hΛ : Λ k = Real.log p := by
      rw [hm, ArithmeticFunction.vonMangoldt_apply_pow hm0,
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    have hlog3 : (1 : ℝ) ≤ Real.log p := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3p : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he h3p)
      rw [Real.log_exp] at h1
      exact h1.le
    exact ⟨hk3, by rw [hΛ]; exact hlog3⟩

private lemma harm_3600_le :
    ∑ k ∈ Finset.Icc (1 : ℕ) 3600, (1 : ℝ) / (k : ℝ) ≤ 8766045502 / (10 ^ 9 : ℝ) := by
  have h1 : ∑ k ∈ Finset.Icc (1 : ℕ) 3600, (1 : ℝ) / (k : ℝ) =
      ∑ i ∈ Finset.range 3600, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by
    refine (Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_).symm
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
    · intro _ _; rfl
  rw [h1]
  have hle : ∑ i ∈ Finset.range 3600, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range 3600, (((1000000000 + i) / (i + 1) : ℕ) : ℝ) / (10 ^ 9 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hnat : 1000000000 ≤ ((1000000000 + i) / (i + 1)) * (i + 1) := by
      have hdm := Nat.div_add_mod (1000000000 + i) (i + 1)
      have hlt := Nat.mod_lt (1000000000 + i) (by omega : 0 < i + 1)
      nlinarith
    have hreal : (1000000000 : ℝ) ≤ (((1000000000 + i) / (i + 1) : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  calc ∑ i ∈ Finset.range 3600, (1 : ℝ) / ((i + 1 : ℕ) : ℝ)
      ≤ (∑ i ∈ Finset.range 3600, (((1000000000 + i) / (i + 1) : ℕ) : ℝ)) / (10 ^ 9 : ℝ) := by
        rw [Finset.sum_div]; exact hle
    _ = ((harmCeil 3600 : ℕ) : ℝ) / (10 ^ 9 : ℝ) := by rw [harmCeil_eq_sum 3600]; push_cast; rfl
    _ = 8766045502 / (10 ^ 9 : ℝ) := by rw [harmCeil_3600]; norm_num

private lemma sum_min_vonMangoldt_3600_ge :
    2134964564 / (10 ^ 9 : ℝ) + (2047 / 2048 : ℝ) * Real.log 2 ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 3600, min (Λ k) 1 / (k : ℝ) := by
  let S_pow2 : Finset ℕ := (Finset.Icc 1 11).image (fun m => 2 ^ m)
  let S_odd : Finset ℕ := (Finset.Icc 1 3600).filter (fun k => isOddPrimePowFast k = true)
  have hsub_pow2 : S_pow2 ⊆ Finset.Icc 1 3600 := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    simp only [Finset.mem_Icc] at hm ⊢
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2 : 2 ^ m ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hm.2
    omega
  have hsub_odd : S_odd ⊆ Finset.Icc 1 3600 := Finset.filter_subset _ _
  have hdisj : Disjoint S_pow2 S_odd := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨m, hm, rfl⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hodd := (Finset.mem_filter.mp hk2).2
    have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have hmod2 : (2 ^ m % 2 == 0) = true := by simp [Nat.mod_eq_zero_of_dvd h2dvd]
    have hmin2 : smallMinFac (2 ^ m) = 2 := by
      unfold smallMinFac primesLt61
      simp [List.find?, hmod2]
    unfold isOddPrimePowFast at hodd
    by_cases hlt : 2 ^ m < 3
    · simp [hlt] at hodd
    · simp [hlt, hmin2] at hodd
  have hle_split : (∑ k ∈ S_pow2, min (Λ k) 1 / (k : ℝ)) + (∑ k ∈ S_odd, min (Λ k) 1 / (k : ℝ)) ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 3600, min (Λ k) 1 / (k : ℝ) := by
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub_pow2 hsub_odd) ?_
    intro k _ _
    exact div_nonneg (le_min ArithmeticFunction.vonMangoldt_nonneg zero_le_one) (Nat.cast_nonneg k)
  have hpow2_eq : ∑ k ∈ S_pow2, min (Λ k) 1 / (k : ℝ) = (2047 / 2048 : ℝ) * Real.log 2 := by
    rw [Finset.sum_image]
    swap
    · intro a _ b _ hab; exact Nat.pow_right_injective (by norm_num : 1 < 2) hab
    have hterm : ∀ m ∈ Finset.Icc 1 11,
        min (Λ (2 ^ m)) 1 / ((2 ^ m : ℕ) : ℝ) = Real.log 2 * ((1 / 2 : ℝ) ^ m) := by
      intro m hm
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hm0,
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_cast
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      rw [min_eq_left hlog2_le]
      push_cast; rw [one_div, inv_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom : ∑ m ∈ Finset.Icc 1 11, (1 / 2 : ℝ) ^ m = 2047 / 2048 := by
      norm_num [Finset.sum_Icc_succ_top]
    rw [hgeom]; ring
  have hodd_ge : 2134964564 / (10 ^ 9 : ℝ) ≤ ∑ k ∈ S_odd, min (Λ k) 1 / (k : ℝ) := by
    have hsum_ge : ∑ k ∈ S_odd, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ S_odd, min (Λ k) 1 / (k : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_mem := Finset.mem_filter.mp hk
      have hs := isOddPrimePowFast_sound (Finset.mem_Icc.mp hk_mem.1).2 hk_mem.2
      rw [min_eq_right hs.2]
    have h1 : ∑ k ∈ S_odd, (1 : ℝ) / (k : ℝ) =
        ∑ i ∈ Finset.range 3600, if isOddPrimePowFast (i + 1) then (1 : ℝ) / ((i +
          1 : ℕ) : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, S_odd, Finset.mem_Icc] at hi ⊢
        exact ⟨⟨by omega, by omega⟩, hi.2⟩
      · intro a _ b _ h; dsimp at h; omega
      · intro k hk
        simp only [Finset.mem_coe, S_odd, Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨k - 1, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simp [Nat.sub_add_cancel hk.1.1, hk.2]⟩
      · intro _ _; rfl
    have hfloor_le : ∑ i ∈ Finset.range 3600,
          ((if isOddPrimePowFast (i + 1) then 1000000000 / (i + 1) else 0 : ℕ) : ℝ) / (10 ^ 9 : ℝ) ≤
        ∑ i ∈ Finset.range 3600,
          if isOddPrimePowFast (i + 1) then (1 : ℝ) / ((i + 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hf : isOddPrimePowFast (i + 1) = true
      · simp only [hf, ↓reduceIte]
        have hpos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hpos]
        have hnat : (1000000000 / (i + 1)) * (i + 1) ≤ 1000000000 := Nat.div_mul_le_self _ _
        have hreal : ((1000000000 / (i + 1) : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ 1000000000 := by
          exact_mod_cast hnat
        linarith
      · simp [hf]
    calc 2134964564 / (10 ^ 9 : ℝ)
        = ((oddPPFloor 3600 : ℕ) : ℝ) / (10 ^ 9 : ℝ) := by rw [oddPPFloor_3600]; norm_num
      _ = (∑ i ∈ Finset.range 3600,
            ((if isOddPrimePowFast (i + 1) then 1000000000 / (i +
              1) else 0 : ℕ) : ℝ)) / (10 ^ 9 : ℝ) := by
          rw [oddPPFloor_eq_sum 3600]; push_cast; rfl
      _ = ∑ i ∈ Finset.range 3600,
            ((if isOddPrimePowFast (i + 1) then 1000000000 / (i +
              1) else 0 : ℕ) : ℝ) / (10 ^ 9 : ℝ) := by
          rw [Finset.sum_div]
      _ ≤ ∑ i ∈ Finset.range 3600,
            if isOddPrimePowFast (i + 1) then (1 : ℝ) / ((i + 1 : ℕ) : ℝ) else 0 := hfloor_le
      _ = ∑ k ∈ S_odd, (1 : ℝ) / (k : ℝ) := h1.symm
      _ ≤ ∑ k ∈ S_odd, min (Λ k) 1 / (k : ℝ) := hsum_ge
  linarith

private lemma log_3600_bounds : 8.18860 < Real.log 3600 ∧ Real.log 3600 < 8.18949 := by
  have heq : (3600 : ℝ) = 2 ^ 12 / (1 + 31 / 225 : ℝ) := by norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hq := log_one_add_ge_quad (by norm_num : (0 : ℝ) ≤ 31 / 225)
  have hc := log_one_add_le_cubic (by norm_num : (0 : ℝ) ≤ 31 / 225)
  push_cast
  constructor <;> linarith

private lemma log_log_3600_lt : Real.log (Real.log 3600) < 2.10313 := by
  have hhi := log_3600_bounds.2
  have hpos : 0 < Real.log 3600 := by linarith [log_3600_bounds.1]
  calc Real.log (Real.log 3600)
      < Real.log 8.18949 := Real.log_lt_log hpos hhi
    _ = Real.log (2 ^ 3 * (8.18949 / 8 : ℝ)) := by norm_num
    _ = 3 * Real.log 2 + Real.log (8.18949 / 8 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    _ ≤ 3 * Real.log 2 + (8.18949 / 8 - 1) := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8.18949 / 8)]
    _ < 2.10313 := by linarith [Real.log_two_lt_d9]

/-- **Explicit upper bound for $\sum_{k \le y} |\Lambda(k) - 1| / k$.** Let $\Lambda$ be the
von Mangoldt function. For every real $y \ge e^{20}$,
$$\sum_{1 \le k \le \lfloor y \rfloor} \frac{|\Lambda(k) - 1|}{k} < 2 \log y - 2 \log \log y.$$

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), eq. (3.1). -/
public theorem sum_abs_vonMangoldt_sub_one_div_le {y : ℝ} (hy : Real.exp 20 ≤ y) :
    ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, |Λ k - 1| / k < 2 * Real.log y - 2 * Real.log (Real.log y) := by
  have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexp9_gt : 8100 < Real.exp 9 := by
    have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h9]
    have hbase : (2.71828 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hnum : (8100 : ℝ) < (2.71828 : ℝ) ^ 9 := by norm_num
    linarith
  have hexp19_gt : 10 ^ 8 < Real.exp 19 := by
    have h19 : Real.exp 19 = (Real.exp 1) ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h19]
    have hbase : (2.71828 : ℝ) ^ 19 < (Real.exp 1) ^ 19 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hnum : (10 ^ 8 : ℝ) < (2.71828 : ℝ) ^ 19 := by norm_num
    linarith
  have hexp20_gt : 2 * 10 ^ 8 < Real.exp 20 := by
    have h20 : Real.exp 20 = Real.exp 19 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h20]; nlinarith
  have hy3600 : (3600 : ℝ) ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlogy20 : 20 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 20) hy
    rwa [Real.log_exp] at this
  set N : ℕ := ⌊y⌋₊
  have hN3600 : 3600 ≤ N := (Nat.le_floor_iff hy0.le).mpr hy3600
  have hN_gt_exp19 : Real.exp 19 < (N : ℝ) := by
    have h1 : y - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one y]
    have h2 : Real.exp 19 + 1 < Real.exp 20 := by
      have h20 : Real.exp 20 = Real.exp 19 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith
  have hid : ∑ k ∈ Finset.Icc 1 N, |Λ k - 1| / (k : ℝ) =
      Tsum y + (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) -
      2 * ∑ k ∈ Finset.Icc 1 N, min (Λ k) 1 / (k : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        |Λ k - 1| / (k : ℝ) = Λ k / k + 1 / k - 2 * (min (Λ k) 1 / k) := by
      intro k _
      have habs : |Λ k - 1| = Λ k + 1 - 2 * min (Λ k) 1 := by
        rcases le_total (Λ k) 1 with h | h
        · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
        · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
      rw [habs]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rfl
  have hH_ub : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤
      8766045502 / (10 ^ 9 : ℝ) + Real.log y - Real.log 3600 := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 3600 ∪ Finset.Icc 3601 N := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 3600) (Finset.Icc 3601 N) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail := harmonic_tail_le (by norm_num : 1 ≤ 3600) hN3600
    have hlogN : Real.log N ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (Nat.floor_le hy0.le)
    have h3600 := harm_3600_le
    linarith
  have hT_ub : Tsum y ≤ Real.log y - 1 + Real.log 4 + 0.005 := by
    have hT := Tsum_le_chebyshev hy1
    have hNpos : (0 : ℝ) < N := by linarith [Real.exp_pos 19]
    have hlogN19 : 19 ≤ Real.log N := by
      have := Real.log_le_log (Real.exp_pos 19) hN_gt_exp19.le
      rwa [Real.log_exp] at this
    have hlogy_le : Real.log y ≤ Real.log N + 1 := by
      have h1 : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : (N : ℝ) + 1 ≤ Real.exp 1 * (N : ℝ) := by nlinarith
      calc Real.log y ≤ Real.log (Real.exp 1 * (N : ℝ)) :=
            Real.log_le_log hy0 (h1.le.trans h2)
        _ = 1 + Real.log N := by rw [Real.log_mul (Real.exp_pos 1).ne' hNpos.ne', Real.log_exp]
        _ = Real.log N + 1 := by ring
    set u : ℝ := Real.log N
    have hN_eq : (N : ℝ) = Real.exp u := (Real.exp_log hNpos).symm
    have hsqrt_eq : Real.sqrt (N : ℝ) = Real.exp (u / 2) := by
      rw [hN_eq, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    have hterm1 : (Real.log y + 1) / (N : ℝ) ≤ 0.0005 := by
      have hexp_ge : Real.exp 19 * (u - 18) ≤ Real.exp u := by
        have h1 := Real.add_one_le_exp (u - 19)
        have h2 : Real.exp u = Real.exp 19 * Real.exp (u - 19) := by rw [← Real.exp_add]; ring_nf
        rw [h2]; nlinarith [Real.exp_pos 19]
      have hnum_le : Real.log y + 1 ≤ 21 * (u - 18) := by linarith
      rw [hN_eq, div_le_iff₀ (Real.exp_pos u)]
      have : 21 ≤ 0.0005 * Real.exp 19 := by linarith
      nlinarith [show 0 < u - 18 by linarith]
    have hterm2 : 2 * Real.log y / Real.sqrt (N : ℝ) ≤ 0.0045 := by
      set v : ℝ := u / 2 with hv_def
      have hv95 : 9.5 ≤ v := by linarith
      have hexp_ge : Real.exp 9 * (v - 8) ≤ Real.exp v := by
        have h1 := Real.add_one_le_exp (v - 9)
        have h2 : Real.exp v = Real.exp 9 * Real.exp (v - 9) := by rw [← Real.exp_add]; ring_nf
        rw [h2]; nlinarith [Real.exp_pos 9]
      have hnum_le : 2 * Real.log y ≤ 36 * (v - 8) := by linarith
      rw [hsqrt_eq, div_le_iff₀ (Real.exp_pos v)]
      have : 36 ≤ 0.0045 * Real.exp 9 := by linarith
      nlinarith [show 0 < v - 8 by linarith]
    linarith
  have hSmin_lb :
      (2134964564 / (10 ^ 9 : ℝ) + (2047 / 2048 : ℝ) * Real.log 2) +
      (Real.log (Real.log y) - Real.log (Real.log 3600) + 1 -
        Tsum 3600 / Real.log 3600 - 1 / Real.log 3600) ≤
      ∑ k ∈ Finset.Icc 1 N, min (Λ k) 1 / (k : ℝ) := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 3600 ∪ Finset.Icc 3601 N := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 3600) (Finset.Icc 3601 N) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead := sum_min_vonMangoldt_3600_ge
    have htail_min : ∑ k ∈ Finset.Icc 3601 N, Λ k / ((k : ℝ) * Real.log k) ≤
        ∑ k ∈ Finset.Icc 3601 N, min (Λ k) 1 / (k : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk3 : 3 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hlogk_gt1 : 1 < Real.log k := by
        have h3k : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith
          [Real.exp_one_lt_d9]) h3k)
        rwa [Real.log_exp] at h1
      have hΛ_le : Λ k ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
      have hΛ_nn : 0 ≤ Λ k := ArithmeticFunction.vonMangoldt_nonneg
      have hmin_ge : Λ k / Real.log k ≤ min (Λ k) 1 := by
        refine le_min ?_ ?_
        · exact div_le_self hΛ_nn hlogk_gt1.le
        · exact (div_le_one (by linarith)).mpr hΛ_le
      have hk0 : (0 : ℝ) < k := by positivity
      calc Λ k / ((k : ℝ) * Real.log k) = (Λ k / Real.log k) / (k : ℝ) := by ring
        _ ≤ min (Λ k) 1 / (k : ℝ) := div_le_div_of_nonneg_right hmin_ge hk0.le
    have hderiv : ∀ u ∈ Set.Icc (3600 : ℝ) y,
        HasDerivAt (fun t : ℝ => -(1 / Real.log t)) (1 / (u * (Real.log u) ^ 2)) u := by
      intro u hu
      have hu1 : 1 < u := by linarith [hu.1]
      have hlog0 : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
      have hneg := ((Real.hasDerivAt_log (by linarith)).inv hlog0).neg
      convert hneg using 1
      · funext t; simp [one_div]
      · field_simp
    have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u *
      (Real.log u) ^ 2)) (Set.Icc (3600 : ℝ) y) := by
      intro u hu
      have hu1 : 1 < u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      have hlogpos : 0 < Real.log u := Real.log_pos hu1
      exact (continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log hu0.ne').pow 2))
        (mul_pos hu0 (sq_pos_of_pos hlogpos)).ne').continuousWithinAt
    have hps := partial_summation_Ioc (fun k => Λ k / (k : ℝ))
      (fun t => -(1 / Real.log t)) (fun u => 1 / (u * (Real.log u) ^ 2))
      (by norm_num) hy3600 hderiv hcont
    have hfloor3600 : ⌊(3600 : ℝ)⌋₊ = 3600 := by norm_num
    have hTdef : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k / (k : ℝ) = Tsum t := fun _ => rfl
    have htail_ps : ∑ k ∈ Finset.Icc 3601 N, Λ k / ((k : ℝ) * Real.log k) =
        Tsum y / Real.log y - Tsum 3600 / Real.log 3600 +
        ∫ u in Set.Ioc (3600 : ℝ) y, Tsum u / (u * (Real.log u) ^ 2) := by
      have hint_eq : ∫ u in Set.Ioc (3600 : ℝ) y, Tsum u / (u * (Real.log u) ^ 2) =
          ∫ u in Set.Ioc (3600 : ℝ) y, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, Λ k / (k : ℝ)) *
            (1 / (u * (Real.log u) ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by rw [hTdef u]; ring
      have hsum_neg : ∑ k ∈ Finset.Icc (⌊(3600 : ℝ)⌋₊ + 1) ⌊y⌋₊,
          (Λ k / (k : ℝ)) * -(1 / Real.log k) =
          -(∑ k ∈ Finset.Icc 3601 N, Λ k / ((k : ℝ) * Real.log k)) := by
        rw [hfloor3600, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hint_eq, hps, hsum_neg, hTdef y, hTdef 3600]
      ring
    have hT_meas : Measurable Tsum :=
      (measurable_of_countable (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, Λ k /
        (k : ℝ))).comp measurable_natFloor
    have hT_int : IntegrableOn (fun u : ℝ => Tsum u / (u *
      (Real.log u) ^ 2)) (Set.Ioc (3600 : ℝ) y) := by
      have hconst_int : IntegrableOn (fun u : ℝ => Tsum y / (u * (Real.log u) ^ 2))
          (Set.Ioc (3600 : ℝ) y) := by
        have hw : IntegrableOn (fun u : ℝ => (1 : ℝ) / (u *
          (Real.log u) ^ 2)) (Set.Ioc (3600 : ℝ) y) :=
          hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hmul : IntegrableOn (fun u : ℝ => Tsum y * (1 / (u *
          (Real.log u) ^ 2))) (Set.Ioc (3600 : ℝ) y) :=
          hw.const_mul (Tsum y)
        exact hmul.congr_fun (fun u _ => by ring) measurableSet_Ioc
      refine hconst_int.mono' (hT_meas.div (measurable_id.mul (Real.measurable_log.pow_const
        2))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu1 : 1 < u := by linarith [hu.1]
      have hT_nn : 0 ≤ Tsum u := Finset.sum_nonneg fun k _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
      have hT_le_y : Tsum u ≤ Tsum y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono
          hu.2)) ?_
        intro k _ _; exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
      have hden : 0 < u * (Real.log u) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos hu1))
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hT_nn hden.le)]
      exact div_le_div_of_nonneg_right hT_le_y hden.le
    have hlb_int : IntegrableOn (fun u : ℝ => (Real.log u - 1) / (u * (Real.log u) ^ 2))
        (Set.Ioc (3600 : ℝ) y) := by
      refine (ContinuousOn.integrableOn_Icc (fun u hu => ?_)).mono_set Set.Ioc_subset_Icc_self
      have hu1 : 1 < u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      have hlogpos : 0 < Real.log u := Real.log_pos hu1
      exact (((Real.continuousAt_log hu0.ne').sub continuousAt_const).div
        (continuousAt_id.mul ((Real.continuousAt_log hu0.ne').pow 2))
        (mul_pos hu0 (sq_pos_of_pos hlogpos)).ne').continuousWithinAt
    have hint_ge : ∫ u in Set.Ioc (3600 : ℝ) y, (Real.log u - 1) / (u * (Real.log u) ^ 2) ≤
        ∫ u in Set.Ioc (3600 : ℝ) y, Tsum u / (u * (Real.log u) ^ 2) := by
      refine setIntegral_mono_on hlb_int hT_int measurableSet_Ioc fun u hu => ?_
      have hu1 : 1 < u := by linarith [hu.1]
      have hden : 0 < u * (Real.log u) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos hu1))
      exact div_le_div_of_nonneg_right (Tsum_ge_log_sub_one hu1.le).le hden.le
    have hint_eval : ∫ u in Set.Ioc (3600 : ℝ) y, (Real.log u - 1) / (u * (Real.log u) ^ 2) =
        (Real.log (Real.log y) - Real.log (Real.log 3600)) -
        (1 / Real.log 3600 - 1 / Real.log y) := by
      rw [← intervalIntegral.integral_of_le hy3600]
      have hder : ∀ u ∈ Set.uIcc (3600 : ℝ) y,
          HasDerivAt (fun t : ℝ => Real.log (Real.log t) + 1 / Real.log t)
            ((Real.log u - 1) / (u * (Real.log u) ^ 2)) u := by
        intro u hu
        rw [Set.uIcc_of_le hy3600] at hu
        have hu1 : 1 < u := by linarith [hu.1]
        have hu0 : u ≠ 0 := by linarith
        have hlogpos : 0 < Real.log u := Real.log_pos hu1
        have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (u * Real.log u)) u :=
          ((Real.hasDerivAt_log hlogpos.ne').comp u (Real.hasDerivAt_log hu0)).congr_deriv
            (by rw [one_div, mul_inv, mul_comm])
        have h2 : HasDerivAt (fun t : ℝ => 1 / Real.log t) (-(1 / (u * (Real.log u) ^ 2))) u := by
          have := (Real.hasDerivAt_log hu0).inv hlogpos.ne'
          convert this using 1
          · funext t; simp [one_div]
          · field_simp [hu0, hlogpos.ne']
        exact (h1.add h2).congr_deriv (by field_simp [hu0, hlogpos.ne']; ring)
      have hint_iv : IntervalIntegrable
          (fun u : ℝ => (Real.log u - 1) / (u * (Real.log u) ^ 2)) volume 3600 y := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hy3600]
        intro u hu
        have hu1 : 1 < u := by linarith [hu.1]
        have hu0 : 0 < u := by linarith
        have hlogpos : 0 < Real.log u := Real.log_pos hu1
        exact (((Real.continuousAt_log hu0.ne').sub continuousAt_const).div
          (continuousAt_id.mul ((Real.continuousAt_log hu0.ne').pow 2))
          (mul_pos hu0 (sq_pos_of_pos hlogpos)).ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_iv]
      ring
    have hTy_ge : 1 - 1 / Real.log y ≤ Tsum y / Real.log y := by
      have hlogpos : 0 < Real.log y := by linarith
      have h1 := (Tsum_ge_log_sub_one hy1).le
      have h2 := div_le_div_of_nonneg_right h1 hlogpos.le
      have hlhs : (Real.log y - 1) / Real.log y = 1 - 1 / Real.log y := by field_simp
      linarith
    linarith
  have hT3600_ub : Tsum 3600 < 8.852 := by
    have h1 := Tsum_le_chebyshev (by norm_num : (1 : ℝ) ≤ 3600)
    have hfl : (⌊(3600 : ℝ)⌋₊ : ℝ) = 3600 := by norm_num
    have hsq : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfl, hsq] at h1
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4] at h1
    linarith [log_3600_bounds.2, Real.log_two_lt_d9]
  have hT3600_div : (Tsum 3600 + 1) / Real.log 3600 < 1.2032 := by
    have hlo := log_3600_bounds.1
    have hpos : 0 < Real.log 3600 := by linarith
    rw [div_lt_iff₀ hpos]
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3600_lo := log_3600_bounds.1
  have hll3600 := log_log_3600_lt
  have hcomb : Tsum 3600 / Real.log 3600 + 1 / Real.log 3600 = (Tsum 3600 + 1) / Real.log 3600 := by
    ring
  rw [hid]
  linarith


end MetaMathlibExt.ElMarraki
