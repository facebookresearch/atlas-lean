/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
import MathlibExt.Probability.BernoulliSumPmf
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.LocalDeMoivreLaplace

/-!
# Esseen's lower bound for the Berry–Esseen constant

This file proves `BerryEsseenWanted.esseen1956LowerBound_holds`: the optimal constant
`BerryEsseenConstant.value` of the i.i.d. Berry–Esseen inequality is at least Esseen's constant
`BerryEsseenConstant.esseenConstant = (√10 + 3) / (6 √(2π))`. It also holds the statement
`BerryEsseenWanted.esseen1956LowerBound` that the theorem proves.

## Proof outline

Fix `0 < p < 1`, write `q = 1 - p`, and let `μ` put mass `p` at `q / √(pq)` and mass `q` at
`-p / √(pq)`. This law has mean `0`, variance `1` and third absolute moment
`(p² + q²) / √(pq)`. A sum of `n` independent copies is an affine image of a binomial count
`K_n` with parameters `n` and `p`, so at the point `(k - np) / √(npq)` the distribution function
of the normalized sum equals `P(K_n ≤ k)`.

For a lattice point `k`, write `δ = k - np` and let
`G(n, k) = P(K_n ≤ k) - 1/2 - P(K_n = k) (1/2 + δ + (q - p)/6 + δ (δ + q) (δ - p) / (3pqn))`.
Adding one trial gives closed forms for `G(n + 1, k) - G(n, k)` and `G(n + 1, k + 1) - G(n, k)`.
Along `k = ⌈np⌉`, where `0 ≤ δ < 1` and the next lattice point `⌈(n + 1) p⌉` is `k` or
`k + 1`, each step is at most a constant times `1 / (n (n + 1))`. An admissible coefficient
makes the distribution function at `⌈np⌉ - 1` and at `⌈np⌉` tend to `1/2`, hence `G → 0` along
`⌈np⌉`, and summing the steps then gives `|G(n, ⌈np⌉)| ≤ c / n` for a constant `c`.

Stirling's formula bounds `√n P(K_n = ⌈np⌉)` below by a sequence that tends to
`1 / √(2πpq)`, and `Φ(x) ≤ 1/2 + x / √(2π)` for `x ≥ 0`. Putting these into the Berry–Esseen
inequality at the point for `k = ⌈np⌉` and letting `n → ∞` shows that every admissible
coefficient is at least `(1/2 + (q - p)/6) / (√(2π) (p² + q²))`. At `p = (4 - √10) / 2` this is
Esseen's constant.

This argument is derived here: an exact recurrence for the binomial distribution function takes
the place of an asymptotic expansion.

## References

[I. Shevtsova, *On the absolute constants in the Berry–Esseen type inequalities for identically
distributed summands* (§1, p. 3)][shevtsova2011absolute] states the bound and credits it to
Esseen (1956); it defines the constant on pp. 1–2 with left-continuous distribution functions,
which give the same supremum (`BerryEsseenWanted.leftRightCDFErrorEquivalence_holds`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant
open Filter Topology

namespace BerryEsseenWanted

/-- **Statement of Esseen's lower bound for the Berry–Esseen constant.** For a probability measure
$\mu$ on $\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, and let $\beta_3(\mu) = \int |x|^3 \, d\mu$. Let $C_0$ be
the optimal i.i.d. Berry–Esseen constant, the infimum of all real $C$ such that
$\Delta_n(\mu) \le C \beta_3(\mu) / \sqrt{n}$ for every integer $n \ge 1$ and every probability
measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment. This
is the proposition that $(\sqrt{10} + 3)/(6\sqrt{2\pi}) \le C_0$.

Source: catalogue C19a, lower row E1956, and retained Shevtsova2011 lines
185-194. The symbolic endpoint is not replaced by its decimal approximation. -/
def esseen1956LowerBound : Prop := esseenConstant ≤ value

/-! ### Binomial masses and distribution functions -/

/-- The binomial point mass `C(n, k) p ^ k (1 - p) ^ (n - k)`. -/
private noncomputable def binomMass (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- The binomial distribution function `∑_{i ≤ k} C(n, i) p ^ i (1 - p) ^ (n - i)`. -/
private noncomputable def binomCdf (p : ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), binomMass p n i

private lemma binomCdf_zero_right (p : ℝ) (n : ℕ) : binomCdf p n 0 = binomMass p n 0 := by
  simp [binomCdf]

private lemma binomCdf_succ_right (p : ℝ) (n k : ℕ) :
    binomCdf p n (k + 1) = binomCdf p n k + binomMass p n (k + 1) :=
  Finset.sum_range_succ _ _

private lemma binomMass_succ_zero (p : ℝ) (n : ℕ) :
    binomMass p (n + 1) 0 = (1 - p) * binomMass p n 0 := by
  simp only [binomMass, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, pow_succ]
  ring

private lemma binomMass_succ_succ (p : ℝ) (n k : ℕ) :
    binomMass p (n + 1) (k + 1) = p * binomMass p n k + (1 - p) * binomMass p n (k + 1) := by
  unfold binomMass
  rw [Nat.choose_succ_succ', Nat.cast_add]
  rcases lt_or_ge k n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show k + m + 1 + 1 - (k + 1) = m + 1 by omega, show k + m + 1 - k = m + 1 by omega,
      show k + m + 1 - (k + 1) = m by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), show n + 1 - (k + 1) = n - k by omega]
    ring

/-- Adding a trial without moving the threshold removes `p` times the mass at the threshold. -/
private lemma binomCdf_succ_left (p : ℝ) (n k : ℕ) :
    binomCdf p (n + 1) k = binomCdf p n k - p * binomMass p n k := by
  induction k with
  | zero => rw [binomCdf_zero_right, binomCdf_zero_right, binomMass_succ_zero]; ring
  | succ k ih =>
    rw [binomCdf_succ_right, ih, binomMass_succ_succ, binomCdf_succ_right]
    ring

private lemma binomCdf_succ_succ (p : ℝ) (n k : ℕ) :
    binomCdf p (n + 1) (k + 1) = binomCdf p n k + (1 - p) * binomMass p n (k + 1) := by
  rw [binomCdf_succ_left, binomCdf_succ_right]
  ring

private lemma binomMass_flat (p : ℝ) (n k : ℕ) :
    binomMass p n k * ((n + 1) * (1 - p)) = binomMass p (n + 1) k * ((n : ℝ) + 1 - k) := by
  unfold binomMass
  rcases le_or_gt k n with h | h
  · have hc : (n.choose k : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k) := by
      have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
      push_cast [Nat.cast_sub (by omega : k ≤ n + 1)] at this
      exact this
    rw [show n + 1 - k = n - k + 1 by omega, pow_succ]
    linear_combination (p ^ k * (1 - p) ^ (n - k) * (1 - p)) * hc
  · rw [Nat.choose_eq_zero_of_lt h]
    rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
    · rw [← h']
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt h']
      ring

private lemma binomMass_up (p : ℝ) (n k : ℕ) :
    binomMass p n k * ((n + 1) * p) = binomMass p (n + 1) (k + 1) * ((k : ℝ) + 1) := by
  unfold binomMass
  have hc : ((n : ℝ) + 1) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Nat.add_sub_add_right, pow_succ]
  linear_combination (p ^ k * (1 - p) ^ (n - k) * p) * hc

private lemma binomMass_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ binomMass p n k := by
  unfold binomMass
  have : 0 ≤ 1 - p := by linarith
  positivity

private lemma binomCdf_self {p : ℝ} (n : ℕ) : binomCdf p n n = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h, binomCdf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold binomMass
  ring

private lemma binomMass_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    binomMass p n k ≤ 1 := by
  rcases le_or_gt k n with h | h
  · rw [← binomCdf_self (p := p) n, binomCdf]
    exact Finset.single_le_sum (fun i _ ↦ binomMass_nonneg hp0 hp1 n i)
      (Finset.mem_range.mpr (by omega))
  · simp [binomMass, Nat.choose_eq_zero_of_lt h]

/-! ### The second-order approximation of the binomial distribution function -/

/-- The correction factor `1/2 + δ + (q - p)/6 + δ (δ + q) (δ - p) / (3 p q n)`, where
`q = 1 - p` and `δ = k - n p`. -/
private noncomputable def corr (p n k : ℝ) : ℝ :=
  1 / 2 + (k - n * p) + (1 - 2 * p) / 6 +
    (k - n * p) * (k - n * p + (1 - p)) * (k - n * p - p) / (3 * p * (1 - p) * n)

/-- The cubic `δ (δ + q) (δ - p) / (3 p q)` with `q = 1 - p`. -/
private noncomputable def cubic (p d : ℝ) : ℝ := d * (d + (1 - p)) * (d - p) / (3 * p * (1 - p))

/-- The error `P(K_n ≤ k) - 1/2 - P(K_n = k) corr(n, k)` of the second-order approximation of
the binomial distribution function. -/
private noncomputable def gap (p : ℝ) (n k : ℕ) : ℝ :=
  binomCdf p n k - 1 / 2 - binomMass p n k * corr p n k

private lemma gap_flat {p : ℝ} (hp : p ≠ 0) (hq : 1 - p ≠ 0) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    gap p (n + 1) k - gap p n k =
      binomMass p (n + 1) k * ((1 - ((k : ℝ) - n * p)) * cubic p ((k : ℝ) - n * p)) /
        (n * ((n + 1) * (1 - p))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hb : binomMass p n k = binomMass p (n + 1) k * ((n : ℝ) + 1 - k) / ((n + 1) * (1 - p)) := by
    rw [eq_div_iff (mul_ne_zero hn1 hq), binomMass_flat]
  unfold gap
  rw [binomCdf_succ_left, hb]
  push_cast
  unfold corr cubic
  field_simp
  ring

private lemma gap_up {p : ℝ} (hp : p ≠ 0) (hq : 1 - p ≠ 0) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    gap p (n + 1) (k + 1) - gap p n k =
      binomMass p (n + 1) (k + 1) * ((1 + ((k : ℝ) - n * p)) * cubic p ((k : ℝ) - n * p)) /
        (n * ((n + 1) * p)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hb : binomMass p n k = binomMass p (n + 1) (k + 1) * ((k : ℝ) + 1) / ((n + 1) * p) := by
    rw [eq_div_iff (mul_ne_zero hn1 hp), binomMass_up]
  have hb' : binomMass p n (k + 1) =
      binomMass p (n + 1) (k + 1) * ((n : ℝ) - k) / ((n + 1) * (1 - p)) := by
    rw [eq_div_iff (mul_ne_zero hn1 hq), binomMass_flat]
    push_cast
    ring
  unfold gap
  rw [binomCdf_succ_succ, hb, hb']
  push_cast
  unfold corr cubic
  field_simp
  ring

/-! ### The lattice point just above the mean -/

/-- The least lattice point `⌈n p⌉` at or above the mean `n p`. -/
private noncomputable def kc (p : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) * p⌉₊

private lemma kc_ge (p : ℝ) (n : ℕ) : (n : ℝ) * p ≤ kc p n := Nat.le_ceil _

private lemma kc_lt {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : (kc p n : ℝ) < n * p + 1 :=
  Nat.ceil_lt_add_one (by positivity)

private lemma kc_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    kc p (n + 1) = kc p n ∨ kc p (n + 1) = kc p n + 1 := by
  have h1 : kc p n ≤ kc p (n + 1) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (by push_cast; linarith) hp0)
  have h2 : kc p (n + 1) ≤ kc p n + 1 := by
    apply Nat.ceil_le.mpr
    have := kc_ge p n
    push_cast
    linarith
  omega

private lemma abs_cubic_le {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |cubic p d| ≤ 2 / (3 * p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  unfold cubic
  rw [abs_div, abs_of_pos (by positivity : 0 < 3 * p * (1 - p)), abs_mul, abs_mul]
  have h1 : |d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h2 : |d + (1 - p)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have h3 : |d - p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  gcongr
  calc |d| * |d + (1 - p)| * |d - p| ≤ 1 * 2 * 1 := by gcongr
    _ = 2 := by norm_num

/-- The constant `4 / (3 p² q²)` in the bound on the increments of `gap` along `⌈n p⌉`. -/
private noncomputable def stepConst (p : ℝ) : ℝ := 4 / (3 * p ^ 2 * (1 - p) ^ 2)

private lemma step_aux {b e E D K m : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (he : |e| ≤ E)
    (hD : 0 < D) (hm : 0 < m) (hK : E * m ≤ K * D) : |b * e / D| ≤ K / m := by
  rw [abs_div, abs_mul, abs_of_nonneg hb0, abs_of_pos hD, div_le_div_iff₀ hD hm]
  have hE : 0 ≤ E := (abs_nonneg e).trans he
  calc b * |e| * m ≤ 1 * E * m := by gcongr
    _ = E * m := by ring
    _ ≤ K * D := hK

private lemma gap_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : n ≠ 0) :
    |gap p (n + 1) (kc p (n + 1)) - gap p n (kc p n)| ≤ stepConst p / (n * (n + 1)) := by
  have hq : 0 < 1 - p := by linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hd0 : 0 ≤ (kc p n : ℝ) - n * p := by linarith [kc_ge p n]
  have hd1 : (kc p n : ℝ) - n * p ≤ 1 := by linarith [kc_lt hp0.le n]
  have hc := abs_cubic_le hp0 hp1 hd0 hd1
  rcases kc_succ hp0.le hp1.le n with h | h
  · rw [h, gap_flat hp0.ne' hq.ne' hn]
    refine step_aux (binomMass_nonneg hp0.le hp1.le _ _) (binomMass_le_one hp0.le hp1.le _ _)
      (E := 2 / (3 * p * (1 - p))) ?_ (by positivity) (by positivity) ?_
    · rw [abs_mul]
      have h1d : |1 - ((kc p n : ℝ) - n * p)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |1 - ((kc p n : ℝ) - n * p)| * |cubic p ((kc p n : ℝ) - n * p)|
          ≤ 1 * (2 / (3 * p * (1 - p))) := by gcongr
        _ = 2 / (3 * p * (1 - p)) := one_mul _
    · have key : 2 / (3 * p * (1 - p)) ≤ stepConst p * (1 - p) := by
        have e : stepConst p * (1 - p) - 2 / (3 * p * (1 - p)) =
            (4 - 2 * p) / (3 * p ^ 2 * (1 - p)) := by
          unfold stepConst; field_simp
        have : 0 ≤ (4 - 2 * p) / (3 * p ^ 2 * (1 - p)) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      calc 2 / (3 * p * (1 - p)) * (n * (n + 1)) ≤ stepConst p * (1 - p) * (n * (n + 1)) := by
            gcongr
        _ = stepConst p * (n * ((n + 1) * (1 - p))) := by ring
  · rw [h, gap_up hp0.ne' hq.ne' hn]
    refine step_aux (binomMass_nonneg hp0.le hp1.le _ _) (binomMass_le_one hp0.le hp1.le _ _)
      (E := 4 / (3 * p * (1 - p))) ?_ (by positivity) (by positivity) ?_
    · rw [abs_mul]
      have h1d : |1 + ((kc p n : ℝ) - n * p)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      calc |1 + ((kc p n : ℝ) - n * p)| * |cubic p ((kc p n : ℝ) - n * p)|
          ≤ 2 * (2 / (3 * p * (1 - p))) := by gcongr
        _ = 4 / (3 * p * (1 - p)) := by ring
    · have key : 4 / (3 * p * (1 - p)) ≤ stepConst p * p := by
        have e : stepConst p * p - 4 / (3 * p * (1 - p)) =
            4 * p / (3 * p * (1 - p) ^ 2) := by
          unfold stepConst; field_simp; ring
        have : 0 ≤ 4 * p / (3 * p * (1 - p) ^ 2) := by positivity
        linarith
      calc 4 / (3 * p * (1 - p)) * (n * (n + 1)) ≤ stepConst p * p * (n * (n + 1)) := by
            gcongr
        _ = stepConst p * (n * ((n + 1) * p)) := by ring

private lemma gap_telescope {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    |gap p N (kc p N) - gap p (N + m) (kc p (N + m))| ≤
      stepConst p * (1 / N - 1 / ((N : ℝ) + m)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := gap_step hp0 hp1 (n := N + m) (by omega)
    push_cast at hstep
    calc |gap p N (kc p N) - gap p (N + (m + 1)) (kc p (N + (m + 1)))|
        ≤ |gap p N (kc p N) - gap p (N + m) (kc p (N + m))| +
          |gap p (N + m + 1) (kc p (N + m + 1)) - gap p (N + m) (kc p (N + m))| := by
          rw [abs_sub_comm (gap p (N + m + 1) _)]
          exact abs_sub_le _ _ _
      _ ≤ stepConst p * (1 / N - 1 / ((N : ℝ) + m)) +
          stepConst p / (((N : ℝ) + m) * ((N : ℝ) + m + 1)) := add_le_add ih hstep
      _ = stepConst p * (1 / N - 1 / ((N : ℝ) + ((m + 1 : ℕ) : ℝ))) := by
          push_cast
          field_simp
          ring

private lemma abs_gap_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlim : Tendsto (fun M ↦ gap p M (kc p M)) atTop (𝓝 0)) {N : ℕ} (hN : N ≠ 0) :
    |gap p N (kc p N)| ≤ stepConst p / N := by
  have hq : 0 < 1 - p := by linarith
  have hK : 0 ≤ stepConst p := by unfold stepConst; positivity
  have hshift : Tendsto (fun m : ℕ ↦ N + m) atTop atTop :=
    (tendsto_add_atTop_nat N).congr fun m ↦ Nat.add_comm m N
  have ht : Tendsto (fun m : ℕ ↦ |gap p N (kc p N) - gap p (N + m) (kc p (N + m))|) atTop
      (𝓝 |gap p N (kc p N) - 0|) :=
    (tendsto_const_nhds.sub (hlim.comp hshift)).abs
  rw [sub_zero] at ht
  refine le_of_tendsto' ht fun m ↦ (gap_telescope hp0 hp1 hN m).trans ?_
  have : 0 ≤ 1 / ((N : ℝ) + m) := by positivity
  rw [div_eq_mul_one_div (stepConst p)]
  nlinarith

/-! ### The standardized two-point law and its binomial sums -/

/-- For a standardized law with mass `p` at `a` and `1 - p` at `b < a`, the probability under its
i.i.d. law that the first `n` coordinates sum to at most `j (a - b) + n b` is the binomial
distribution function `P(K_n ≤ j)`: almost surely that happens exactly when at most `j` of these
coordinates equal `a`. -/
private lemma iidLaw_bernoulli_sum_le {a b p : ℝ} (hab : b < a) (hp : p ∈ unitInterval)
    (hstd : IsStandardizedLaw (bernoulliMeasure a b ⟨p, hp⟩)) (n j : ℕ) :
    (iidLaw (bernoulliMeasure a b ⟨p, hp⟩)).real
        {ω | ∑ i ∈ Finset.range n, ω i ≤ (j : ℝ) * (a - b) + n * b} = binomCdf p n j := by
  classical
  have := iidLaw_probability hstd
  let g : ℝ → ℕ := fun x ↦ if x = a then 1 else 0
  have hg : Measurable g := measurable_const.ite (measurableSet_singleton a) measurable_const
  have hga : g a = 1 := by simp [g]
  have hgb : g b = 0 := by simp [g, hab.ne]
  let Y : Fin n → (ℕ → ℝ) → ℕ := fun i ω ↦ g (ω i)
  have hmeas : ∀ i, Measurable (Y i) := fun i ↦ hg.comp (measurable_pi_apply _)
  have hY : ∀ i, IsBernoulliRV (Y i) (iidLaw (bernoulliMeasure a b ⟨p, hp⟩)) p := by
    intro i
    refine ⟨hp, (hmeas i).aemeasurable, ?_⟩
    rw [show Y i = g ∘ (fun ω : ℕ → ℝ ↦ ω i) from rfl,
      ← Measure.map_map hg (measurable_pi_apply _), iidLaw_map_eval hstd,
      map_bernoulliMeasure, hga, hgb]
  have hind : iIndepFun Y (iidLaw (bernoulliMeasure a b ⟨p, hp⟩)) :=
    ((iidLaw_independent hstd).comp (fun _ ↦ g) (fun _ ↦ hg)).precomp Fin.val_injective
  have hae : ∀ᵐ ω ∂(iidLaw (bernoulliMeasure a b ⟨p, hp⟩)), ∀ i, ω i = a ∨ ω i = b := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hS : MeasurableSet ({a, b}ᶜ : Set ℝ) := ((measurableSet_singleton b).insert a).compl
    rw [ae_iff, show {ω : ℕ → ℝ | ¬(ω i = a ∨ ω i = b)} = (fun ω ↦ ω i) ⁻¹' ({a, b}ᶜ) by
      ext ω; simp, ← Measure.map_apply (measurable_pi_apply i) hS, iidLaw_map_eval hstd]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ hS (by simp) (by simp)
  have hsum : ∀ ω : ℕ → ℝ, (∀ i, ω i = a ∨ ω i = b) →
      ∑ i ∈ Finset.range n, ω i = ((∑ i, Y i ω : ℕ) : ℝ) * (a - b) + n * b := by
    intro ω hω
    have hcoord : ∀ i, ω i = (g (ω i) : ℝ) * (a - b) + b := by
      intro i
      rcases hω i with h | h
      · rw [h, hga]; ring
      · rw [h, hgb]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (g (ω i) : ℝ)) n]
  have hset : {ω | ∑ i ∈ Finset.range n, ω i ≤ (j : ℝ) * (a - b) + n * b}
      =ᵐ[iidLaw (bernoulliMeasure a b ⟨p, hp⟩)] {ω | (∑ i, Y i ω) ≤ j} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae] with ω hω
    rw [hsum ω hω, add_le_add_iff_right, mul_le_mul_iff_left₀ (sub_pos.mpr hab), Nat.cast_le]
  have hKmeas : Measurable (fun ω ↦ ∑ i, Y i ω) := Finset.measurable_sum _ fun i _ ↦ hmeas i
  rw [measureReal_congr hset, show {ω : ℕ → ℝ | (∑ i, Y i ω) ≤ j} =
      ⋃ i ∈ Finset.range (j + 1), (fun ω ↦ ∑ i, Y i ω) ⁻¹' {i} by
    ext ω; simp, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [measureReal_def]
    exact bernoulli_sum_pmf_iid hY hind hmeas i
  · intro i _ i' _ hii'
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr hii')
  · intro i _
    exact hKmeas (measurableSet_singleton i)

/-- The standardized two-point law with mass `p` at `(1 - p) / √(p (1 - p))` and mass `1 - p` at
`-p / √(p (1 - p))`. -/
private noncomputable def twoPoint (p : ℝ) (hp : p ∈ unitInterval) : Measure ℝ :=
  bernoulliMeasure ((1 - p) / Real.sqrt (p * (1 - p))) (-p / Real.sqrt (p * (1 - p))) ⟨p, hp⟩

private lemma twoPoint_integral (p : ℝ) (hp : p ∈ unitInterval) (f : ℝ → ℝ) :
    ∫ x, f x ∂twoPoint p hp =
      p * f ((1 - p) / Real.sqrt (p * (1 - p))) + (1 - p) * f (-p / Real.sqrt (p * (1 - p))) := by
  rw [twoPoint, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]

private lemma twoPoint_isStandardized {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsStandardizedLaw (twoPoint p ⟨hp0.le, hp1.le⟩) := by
  have hq : 0 < 1 - p := by linarith
  have ht : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  have ht2 : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (by positivity)
  have hint (f : ℝ → ℝ) : Integrable f (twoPoint p ⟨hp0.le, hp1.le⟩) :=
    integrable_bernoulliMeasure _ _ _ f
  have hprob : IsProbabilityMeasure (twoPoint p ⟨hp0.le, hp1.le⟩) := by
    unfold twoPoint; infer_instance
  have h1 : ∫ x, x ∂twoPoint p ⟨hp0.le, hp1.le⟩ = 0 := by
    rw [twoPoint_integral p _ fun x ↦ x]
    field_simp
    ring
  have h2 : ∫ x, x ^ 2 ∂twoPoint p ⟨hp0.le, hp1.le⟩ = 1 := by
    rw [twoPoint_integral p _ fun x ↦ x ^ 2, div_pow, div_pow, ht2]
    field_simp
    ring
  refine ⟨hprob, h1, ?_, (memLp_three_iff_integrable_absCube _).mpr (hint _)⟩
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (hint _))]
  simp only [Pi.pow_apply, id_eq, h1, h2]
  norm_num

private lemma twoPoint_thirdMoment {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    thirdMoment (twoPoint p ⟨hp0.le, hp1.le⟩) =
      (p ^ 2 + (1 - p) ^ 2) / Real.sqrt (p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have ht : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  have ht2 : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (by positivity)
  rw [thirdMoment, twoPoint_integral p _ fun x ↦ |x| ^ 3, abs_of_pos (div_pos hq ht),
    abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hp0) ht), neg_div, neg_neg, div_pow,
    div_pow, show Real.sqrt (p * (1 - p)) ^ 3 = Real.sqrt (p * (1 - p)) ^ 2 *
      Real.sqrt (p * (1 - p)) by ring, ht2]
  field_simp
  ring

/-- At the lattice points `(j - n p) / √(n p (1 - p))`, the distribution function of the
normalized sum of `n` independent copies of the two-point law is the binomial distribution
function. -/
private lemma twoPoint_cdf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    cdf (normalizedLaw (twoPoint p ⟨hp0.le, hp1.le⟩) ⟨n, hn⟩)
        (((j : ℝ) - n * p) / (Real.sqrt (p * (1 - p)) * Real.sqrt n)) = binomCdf p n j := by
  have hq : 0 < 1 - p := by linarith
  have ht : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hab : -p / Real.sqrt (p * (1 - p)) < (1 - p) / Real.sqrt (p * (1 - p)) :=
    div_lt_div_of_pos_right (by linarith) ht
  have hstd := twoPoint_isStandardized hp0 hp1
  refine (normalized_cdf_eq hstd _ _).trans ?_
  rw [← iidLaw_bernoulli_sum_le hab ⟨hp0.le, hp1.le⟩ hstd n j]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, normalizedSum]
  rw [div_le_iff₀ hsn, div_mul_eq_mul_div, mul_div_mul_right _ _ hsn.ne']
  congr! 1
  field_simp
  ring

/-! ### The standard normal distribution function to the right of the origin -/

/-- Since the standard normal density is at most `1 / √(2π)`, `Φ(x) ≤ 1/2 + x / √(2π)` for
`x ≥ 0`. -/
private lemma normalCDF_le {x : ℝ} (hx : 0 ≤ x) :
    normalCDF x ≤ 1 / 2 + x / Real.sqrt (2 * Real.pi) := by
  unfold normalCDF
  rcases hx.eq_or_lt with rfl | hx
  · rw [cdf_gaussianReal_zero]
    simp
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun y ↦ cdf (gaussianReal 0 1) y)
    (gaussianPDFReal 0 1) hx (HasDerivAt.continuousOn fun y _ ↦ hasDerivAt_stdNormal_cdf y)
    (fun y _ ↦ hasDerivAt_stdNormal_cdf y)
  have hle : gaussianPDFReal 0 1 c ≤ 1 / Real.sqrt (2 * Real.pi) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, one_div]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have := sq_nonneg c
    rw [neg_div]
    linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hc, cdf_gaussianReal_zero, sub_zero, div_le_iff₀ hx] at hle
  rw [div_eq_mul_one_div x]
  linarith

/-! ### A Stirling lower bound for the binomial mass near the mean -/

private lemma exp_le_pow {x : ℝ} (hx : 0 < x) (m : ℕ) : Real.exp (m * (1 - x⁻¹)) ≤ x ^ m := by
  rw [← Real.exp_log (pow_pos hx m), Real.log_pow]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) (Nat.cast_nonneg m))

/-- For `n p ≤ k ≤ n p + 1` with `0 < k < n`,
`P(K_n = k) ≥ √π / (s_k s_{n-k}) · √(n / (2 k (n - k))) · exp(-1 / (n p (1 - p)))`, where `s` is
the Stirling sequence `m! / (√(2m) (m/e)^m)`. -/
private lemma binomMass_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N k : ℕ} (hk0 : 0 < k)
    (hkN : k < N) (hd0 : (N : ℝ) * p ≤ k) (hd1 : (k : ℝ) ≤ N * p + 1) :
    Real.sqrt Real.pi / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k)) *
        Real.sqrt (N / (2 * k * ((N - k : ℕ) : ℝ))) * Real.exp (-1 / (N * p * (1 - p))) ≤
      binomMass p N k := by
  have hq : 0 < 1 - p := by linarith
  obtain ⟨M, hMpos, rfl⟩ : ∃ M, 0 < M ∧ N = k + M := ⟨N - k, by omega, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  push_cast at hd0 hd1 ⊢
  have hs : Real.sqrt Real.pi ≤ Stirling.stirlingSeq (k + M) :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hs0 : 0 < Stirling.stirlingSeq (k + M) := (Real.sqrt_pos.mpr Real.pi_pos).trans_le hs
  have hs1 : 0 < Stirling.stirlingSeq k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk0
    exact Stirling.stirlingSeq'_pos _
  have hs2 : 0 < Stirling.stirlingSeq M := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_lt hMpos
    exact Stirling.stirlingSeq'_pos _
  have hpow : Real.exp (-1 / ((k + M) * p * (1 - p))) ≤
      ((k + M) * p / k) ^ k * ((k + M) * (1 - p) / M) ^ M := by
    have h1 := exp_le_pow (x := (k + M) * p / k) (by positivity) k
    have h2 := exp_le_pow (x := (k + M) * (1 - p) / M) (by positivity) M
    calc Real.exp (-1 / ((k + M) * p * (1 - p)))
        ≤ Real.exp (k * (1 - ((k + M) * p / k)⁻¹) + M * (1 - ((k + M) * (1 - p) / M)⁻¹)) := by
          apply Real.exp_le_exp.mpr
          have e : (k : ℝ) * (1 - ((k + M) * p / k)⁻¹) + M * (1 - ((k + M) * (1 - p) / M)⁻¹) =
              -(k - (k + M) * p) ^ 2 / ((k + M) * p * (1 - p)) := by
            field_simp
            ring
          rw [e]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
      _ = _ := Real.exp_add _ _
      _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hsq : Real.sqrt (2 * (k + M)) =
      Real.sqrt ((k + M) / (2 * k * M)) * (Real.sqrt (2 * k) * Real.sqrt (2 * M)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hid : binomMass p (k + M) k =
      Stirling.stirlingSeq (k + M) / (Stirling.stirlingSeq k * Stirling.stirlingSeq M) *
        Real.sqrt ((k + M) / (2 * k * M)) *
          (((k + M) * p / k) ^ k * ((k + M) * (1 - p) / M) ^ M) := by
    rw [binomMass, Nat.cast_choose ℝ (Nat.le_add_right k M), Nat.add_sub_cancel_left,
      factorial_eq_stirlingSeq_mul (k + M) (by omega), factorial_eq_stirlingSeq_mul k hk0,
      factorial_eq_stirlingSeq_mul M hMpos]
    push_cast
    rw [hsq]
    simp only [div_pow, mul_pow, pow_add]
    field_simp
  rw [hid]
  gcongr

/-! ### Limits along the lattice points `⌈n p⌉` -/

private lemma kc_le {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) : kc p n ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp1)

private lemma kc_pos {p : ℝ} (hp0 : 0 < p) {n : ℕ} (hn : 0 < n) : 0 < kc p n :=
  Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hp0)

private lemma kc_tendsto {p : ℝ} (hp0 : 0 < p) : Tendsto (kc p) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp0)

private lemma sub_kc_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n ↦ n - kc p n) atTop atTop := by
  have hq : 0 < 1 - p := by linarith
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.atTop_mul_const hq))
  rw [Nat.cast_sub (kc_le hp1.le n)]
  linarith [kc_lt hp0.le n]

private lemma kc_div_tendsto {p : ℝ} (hp0 : 0 < p) :
    Tendsto (fun n : ℕ ↦ (kc p n : ℝ) / n) atTop (𝓝 p) := by
  have h1 : Tendsto (fun n : ℕ ↦ p + 1 / (n : ℝ)) atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact kc_ge p n
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hnr, add_mul, one_div_mul_cancel hnr.ne']
    linarith [kc_lt hp0.le n]

/-- The Stirling lower bound of `binomMass_ge` at the lattice point `⌈n p⌉`. -/
private noncomputable def stirlingLower (p : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt Real.pi / (Stirling.stirlingSeq (kc p n) * Stirling.stirlingSeq (n - kc p n)) *
    Real.sqrt (n / (2 * kc p n * ((n - kc p n : ℕ) : ℝ))) * Real.exp (-1 / (n * p * (1 - p)))

private lemma stirlingLower_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * stirlingLower p n) atTop
      (𝓝 (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))))) := by
  have hq : 0 < 1 - p := by linarith
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (kc_tendsto hp0)
  have hs2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (sub_kc_tendsto hp0 hp1)
  have hr := kc_div_tendsto hp0
  have hroot : Tendsto (fun n : ℕ ↦ Real.sqrt n *
      Real.sqrt (n / (2 * kc p n * ((n - kc p n : ℕ) : ℝ)))) atTop
      (𝓝 (Real.sqrt (1 / (2 * p * (1 - p))))) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 / (2 * ((kc p n : ℝ) / n) * (1 - (kc p n : ℝ) / n)))
        atTop (𝓝 (1 / (2 * p * (1 - p)))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.mul hr).mul (tendsto_const_nhds.sub hr))
        (by positivity)
    refine hlim.sqrt.congr' ?_
    filter_upwards [eventually_gt_atTop 0, (sub_kc_tendsto hp0 hp1).eventually_gt_atTop 0]
      with n hn hkn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk : (0 : ℝ) < kc p n := Nat.cast_pos.mpr (kc_pos hp0 hn)
    have hkn' : (0 : ℝ) < ((n - kc p n : ℕ) : ℝ) := Nat.cast_pos.mpr hkn
    rw [← Real.sqrt_mul hnr.le, Nat.cast_sub (kc_le hp1.le n)]
    rw [Nat.cast_sub (kc_le hp1.le n)] at hkn'
    congr 1
    field_simp
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-1 / (n * p * (1 - p)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -1 / ((n : ℝ) * p * (1 - p))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_mul_const hp0).atTop_mul_const hq)
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h
    exact h
  have hall := ((tendsto_const_nhds (x := Real.sqrt Real.pi)).div (hs1.mul hs2)
    (by positivity)).mul hroot |>.mul hexp
  have hval : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) *
      Real.sqrt (1 / (2 * p * (1 - p))) * 1 =
      1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) := by
    have ht : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [mul_one, one_div (2 * p * (1 - p)), Real.sqrt_inv, mul_assoc 2 p,
      Real.sqrt_mul zero_le_two (p * (1 - p)), Real.sqrt_mul zero_le_two Real.pi]
    field_simp
  rw [← hval]
  refine hall.congr fun n ↦ ?_
  unfold stirlingLower
  simp only [Function.comp_apply, Pi.div_apply]
  ring

private lemma normalCDF_tendsto_zero : Tendsto normalCDF (𝓝 0) (𝓝 (1 / 2)) := by
  have h := (hasDerivAt_stdNormal_cdf 0).continuousAt
  rw [ContinuousAt, cdf_gaussianReal_zero] at h
  exact h

/-- Along `⌈n p⌉`, the error of the second-order approximation tends to zero; this uses an
admissible Berry–Esseen coefficient only through `Δ_n → 0`. -/
private lemma gap_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {C : ℝ} (hC : IsAdmissible C) :
    Tendsto (fun n ↦ gap p n (kc p n)) atTop (𝓝 0) := by
  have hq : 0 < 1 - p := by linarith
  have ht : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  have hstd := twoPoint_isStandardized hp0 hp1
  have herr : ∀ n : ℕ, 0 < n → ∀ j : ℕ, |binomCdf p n j - normalCDF (((j : ℝ) - n * p) /
      (Real.sqrt (p * (1 - p)) * Real.sqrt n))| ≤
      C * thirdMoment (twoPoint p ⟨hp0.le, hp1.le⟩) / Real.sqrt n := by
    intro n hn j
    have h := (pointwise_le_kolmogorovError _ ⟨n, hn⟩
      (((j : ℝ) - n * p) / (Real.sqrt (p * (1 - p)) * Real.sqrt n))).trans (hC _ hstd ⟨n, hn⟩)
    rwa [twoPoint_cdf hp0 hp1 hn j] at h
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hCβ : Tendsto (fun n : ℕ ↦ C * thirdMoment (twoPoint p ⟨hp0.le, hp1.le⟩) /
      Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (Real.sqrt (p * (1 - p)) * Real.sqrt n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsqrt.const_mul_atTop ht)
  -- the distribution function at the lattice points `⌈n p⌉` and `⌈n p⌉ - 1` tends to `1/2`
  have hcdf : ∀ c : ℝ, 0 ≤ c → ∀ j : ℕ → ℕ,
      (∀ᶠ n in atTop, (j n : ℝ) - n * p ∈ Set.Icc (-c) c) →
      Tendsto (fun n ↦ binomCdf p n (j n)) atTop (𝓝 (1 / 2)) := by
    intro c hc j hj
    have hx : Tendsto (fun n : ℕ ↦ ((j n : ℝ) - n * p) /
        (Real.sqrt (p * (1 - p)) * Real.sqrt n)) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦ c * (1 / (Real.sqrt (p * (1 - p)) * Real.sqrt n)))
          atTop (𝓝 0) := by simpa using hinv.const_mul c
      have hlo : Tendsto (fun n : ℕ ↦ -c * (1 / (Real.sqrt (p * (1 - p)) * Real.sqrt n)))
          atTop (𝓝 0) := by simpa using hinv.const_mul (-c)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
      · filter_upwards [hj, eventually_gt_atTop 0] with n hn hn0
        have : 0 < Real.sqrt (p * (1 - p)) * Real.sqrt n :=
          mul_pos ht (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0))
        rw [mul_one_div, div_le_div_iff_of_pos_right this]
        exact hn.1
      · filter_upwards [hj, eventually_gt_atTop 0] with n hn hn0
        have : 0 < Real.sqrt (p * (1 - p)) * Real.sqrt n :=
          mul_pos ht (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0))
        rw [mul_one_div, div_le_div_iff_of_pos_right this]
        exact hn.2
    have hd : Tendsto (fun n ↦ binomCdf p n (j n) - normalCDF (((j n : ℝ) - n * p) /
        (Real.sqrt (p * (1 - p)) * Real.sqrt n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hCβ
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact herr n hn (j n)
    simpa using (normalCDF_tendsto_zero.comp hx).add hd
  have hF := hcdf 1 zero_le_one (kc p) (Eventually.of_forall fun n ↦ ⟨by
    linarith [kc_ge p n], by linarith [kc_lt hp0.le n]⟩)
  have hF' := hcdf 1 zero_le_one (fun n ↦ kc p n - 1) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_sub (kc_pos hp0 hn), Nat.cast_one]
    exact ⟨by linarith [kc_ge p n], by linarith [kc_lt hp0.le n]⟩)
  have hB : Tendsto (fun n ↦ binomMass p n (kc p n)) atTop (𝓝 0) := by
    have := hF.sub hF'
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : binomCdf p n (kc p n) = binomCdf p n (kc p n - 1) + binomMass p n (kc p n) := by
      obtain ⟨k, hk⟩ : ∃ k, kc p n = k + 1 := ⟨kc p n - 1, by have := kc_pos hp0 hn; omega⟩
      rw [hk, binomCdf_succ_right, Nat.add_sub_cancel]
    rw [h1]
    ring
  -- the correction factor is bounded
  have hcorr : ∀ n : ℕ, 0 < n → |corr p n (kc p n)| ≤ 2 + 2 / (3 * p * (1 - p)) := by
    intro n hn
    have hnr : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hd0 : 0 ≤ (kc p n : ℝ) - n * p := by linarith [kc_ge p n]
    have hd1 : (kc p n : ℝ) - n * p ≤ 1 := by linarith [kc_lt hp0.le n]
    have hc := abs_cubic_le hp0 hp1 hd0 hd1
    have he : corr p n (kc p n) = 1 / 2 + ((kc p n : ℝ) - n * p) + (1 - 2 * p) / 6 +
        cubic p ((kc p n : ℝ) - n * p) / n := by
      unfold corr cubic
      field_simp
    rw [he]
    have hcn : |cubic p ((kc p n : ℝ) - n * p) / n| ≤ 2 / (3 * p * (1 - p)) := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n)]
      exact (div_le_self (abs_nonneg _) hnr).trans hc
    have h16 : |(1 - 2 * p) / 6| ≤ 1 / 6 := by
      rw [abs_le]; constructor <;> linarith
    calc |1 / 2 + ((kc p n : ℝ) - n * p) + (1 - 2 * p) / 6 + cubic p ((kc p n : ℝ) - n * p) / n|
        ≤ |1 / 2 + ((kc p n : ℝ) - n * p)| + |(1 - 2 * p) / 6| +
          |cubic p ((kc p n : ℝ) - n * p) / n| := abs_add_three _ _ _
      _ ≤ 3 / 2 + 1 / 6 + 2 / (3 * p * (1 - p)) := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ ≤ 2 + 2 / (3 * p * (1 - p)) := by linarith
  have hBc : Tendsto (fun n ↦ binomMass p n (kc p n) * corr p n (kc p n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hB.mul_const (2 + 2 / (3 * p * (1 - p))))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (binomMass_nonneg hp0.le hp1.le n _)]
    exact mul_le_mul_of_nonneg_left (hcorr n hn) (binomMass_nonneg hp0.le hp1.le n _)
  have := (hF.sub_const (1 / 2)).sub hBc
  rw [sub_self, sub_zero] at this
  exact this

/-! ### Esseen's bound for each two-point law -/

/-- If `C` is an admissible coefficient, `N > 0` and `⌈N p⌉ < N`, then `C β₃` for the two-point
law is at least the explicit expression on the left, a lower bound for `√N` times the
distribution-function error at the lattice point `⌈N p⌉`, built from the Stirling lower bound. -/
private lemma key_ineq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {C : ℝ} (hC : IsAdmissible C)
    {N : ℕ} (hN : 0 < N) (hkN : kc p N < N) :
    Real.sqrt N * stirlingLower p N * (1 / 2 + (1 - 2 * p) / 6) -
        |Real.sqrt N * stirlingLower p N -
          1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)))| -
        (stepConst p + 2 / (3 * p * (1 - p))) / Real.sqrt N ≤
      C * thirdMoment (twoPoint p ⟨hp0.le, hp1.le⟩) := by
  have hq : 0 < 1 - p := by linarith
  have ht : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  have hw : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have hr2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have hd0 : 0 ≤ (kc p N : ℝ) - N * p := by linarith [kc_ge p N]
  have hd1 : (kc p N : ℝ) - N * p ≤ 1 := by linarith [kc_lt hp0.le N]
  have hB0 := binomMass_nonneg hp0.le hp1.le N (kc p N)
  have hB1 := binomMass_le_one hp0.le hp1.le N (kc p N)
  have hLB : stirlingLower p N ≤ binomMass p N (kc p N) :=
    binomMass_ge hp0 hp1 (kc_pos hp0 hN) hkN (kc_ge p N) (kc_lt hp0.le N).le
  have hΔ : binomCdf p N (kc p N) - normalCDF (((kc p N : ℝ) - N * p) /
      (Real.sqrt (p * (1 - p)) * Real.sqrt N)) ≤
      C * thirdMoment (twoPoint p ⟨hp0.le, hp1.le⟩) / Real.sqrt N := by
    have h := (pointwise_le_kolmogorovError _ ⟨N, hN⟩ (((kc p N : ℝ) - N * p) /
      (Real.sqrt (p * (1 - p)) * Real.sqrt N))).trans
      (hC _ (twoPoint_isStandardized hp0 hp1) ⟨N, hN⟩)
    rw [twoPoint_cdf hp0 hp1 hN] at h
    exact (le_abs_self _).trans h
  have hgap : -(stepConst p / N) ≤ gap p N (kc p N) :=
    (neg_le_neg (abs_gap_le hp0 hp1 (gap_tendsto hp0 hp1 hC) hN.ne')).trans (neg_abs_le _)
  have hΦ := normalCDF_le (x := ((kc p N : ℝ) - N * p) / (Real.sqrt (p * (1 - p)) *
    Real.sqrt N)) (by positivity)
  have hF : binomCdf p N (kc p N) =
      gap p N (kc p N) + 1 / 2 + binomMass p N (kc p N) * corr p N (kc p N) := by
    unfold gap; ring
  have hcorr : corr p N (kc p N) = (1 / 2 + (1 - 2 * p) / 6) + ((kc p N : ℝ) - N * p) +
      cubic p ((kc p N : ℝ) - N * p) / N := by
    unfold corr cubic
    field_simp
    ring
  have hcub := abs_cubic_le hp0 hp1 hd0 hd1
  have hc₀ : 0 < 1 / 2 + (1 - 2 * p) / 6 := by linarith
  generalize hβ : C * thirdMoment (twoPoint p ⟨hp0.le, hp1.le⟩) = Cβ at hΔ ⊢
  generalize hd : (kc p N : ℝ) - N * p = d at hd0 hd1 hΔ hΦ hcorr hcub
  generalize hB : binomMass p N (kc p N) = B at hB0 hB1 hLB hF
  generalize hg : stirlingLower p N = g at hLB ⊢
  generalize hu : cubic p d = u at hcorr hcub
  generalize hc : 1 / 2 + (1 - 2 * p) / 6 = c₀ at hcorr hc₀ ⊢
  set L := 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) with hL
  set r := Real.sqrt N with hr_def
  set K₂ := 2 / (3 * p * (1 - p)) with hK₂
  -- Step A: the distribution function bound multiplied by `√N`
  have hA1 : B * corr p N (kc p N) - d / (Real.sqrt (p * (1 - p)) * r) /
      Real.sqrt (2 * Real.pi) - stepConst p / N ≤ Cβ / r := by
    linarith
  have hA2 := mul_le_mul_of_nonneg_left hA1 hr.le
  have e1 : r * (Cβ / r) = Cβ := by field_simp
  have e2 : r * (d / (Real.sqrt (p * (1 - p)) * r) / Real.sqrt (2 * Real.pi)) = d * L := by
    rw [hL]; field_simp
  have e3 : r * (stepConst p / N) = stepConst p / r := by
    rw [← hr2]; field_simp
  have e4 : r * (B * corr p N (kc p N)) = (r * B) * (c₀ + d) + (r * B) * (u / N) := by
    rw [hcorr]; ring
  have hA5 : |(r * B) * (u / N)| ≤ K₂ / r := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos hNr]
    calc r * B * (|u| / N) ≤ r * 1 * (K₂ / N) := by gcongr
      _ = K₂ / r := by rw [← hr2]; field_simp
  rw [mul_sub, mul_sub, e1, e2, e3, e4] at hA2
  -- Step B: replace `√N P(K_N = ⌈N p⌉)` by its Stirling lower bound
  have hB2 : r * g * c₀ - |r * g - L| ≤ (r * B) * (c₀ + d) - d * L := by
    have h1 : r * g ≤ r * B := mul_le_mul_of_nonneg_left hLB hr.le
    have h2 : r * g * (c₀ + d) ≤ (r * B) * (c₀ + d) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : -(d * |r * g - L|) ≤ d * (r * g - L) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hd0
    have h4 : d * |r * g - L| ≤ |r * g - L| :=
      mul_le_of_le_one_left (abs_nonneg _) hd1
    nlinarith
  have hsplit : (stepConst p + K₂) / r = stepConst p / r + K₂ / r := add_div _ _ _
  rw [hsplit]
  linarith [neg_abs_le ((r * B) * (u / N))]

/-- If `C` is an admissible Berry–Esseen coefficient and `0 < p < 1`, then
`(1/2 + (q - p)/6) / (√(2π) (p² + q²)) ≤ C`, where `q = 1 - p`. The proof lets `N → ∞` in
`key_ineq` for the two-point law with masses `p` and `q`. -/
private lemma two_point_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {C : ℝ}
    (hC : IsAdmissible C) :
    (1 / 2 + (1 - 2 * p) / 6) / (Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2)) ≤ C := by
  have hq : 0 < 1 - p := by linarith
  have ht : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  have hw : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := stirlingLower_tendsto hp0 hp1
  have hf := ((h1.mul_const (1 / 2 + (1 - 2 * p) / 6)).sub
    ((h1.sub_const (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))))).abs)).sub
    ((tendsto_const_nhds (x := stepConst p + 2 / (3 * p * (1 - p)))).div_atTop hsqrt)
  rw [sub_self, abs_zero, sub_zero, sub_zero] at hf
  have hev : ∀ᶠ N in atTop, kc p N < N := by
    filter_upwards [eventually_gt_atTop ⌈1 / (1 - p)⌉₊] with N hN
    have hNr : 1 / (1 - p) < N := (Nat.le_ceil _).trans_lt (by exact_mod_cast hN)
    have h' : 1 < N * (1 - p) := by rwa [div_lt_iff₀ hq] at hNr
    have : (kc p N : ℝ) < N := by linarith [kc_lt hp0.le N]
    exact_mod_cast this
  have hmain := le_of_tendsto hf (by
    filter_upwards [eventually_gt_atTop 0, hev] with N hN hkN
    exact key_ineq hp0 hp1 hC hN hkN)
  rw [twoPoint_thirdMoment hp0 hp1] at hmain
  rw [div_le_iff₀ (by positivity)]
  have e : C * (Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2)) =
      C * ((p ^ 2 + (1 - p) ^ 2) / Real.sqrt (p * (1 - p))) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) := by
    field_simp
  rw [e, ← div_le_iff₀ (by positivity)]
  calc (1 / 2 + (1 - 2 * p) / 6) / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)))
      = 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
          (1 / 2 + (1 - 2 * p) / 6) := by ring
    _ ≤ _ := hmain

/-- Esseen's constant is the value of the two-point bound at `p = (4 - √10) / 2`. -/
private lemma esseenConstant_eq :
    esseenConstant = (1 / 2 + (1 - 2 * ((4 - Real.sqrt 10) / 2)) / 6) /
      (Real.sqrt (2 * Real.pi) * (((4 - Real.sqrt 10) / 2) ^ 2 +
        (1 - (4 - Real.sqrt 10) / 2) ^ 2)) := by
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs3 : 3 < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hw : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < ((4 - Real.sqrt 10) / 2) ^ 2 + (1 - (4 - Real.sqrt 10) / 2) ^ 2 := by
    nlinarith
  rw [esseenConstant, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.sqrt (2 * Real.pi) * (Real.sqrt 10 - 3) / 2) * hs

/-- Every admissible Berry–Esseen coefficient is at least Esseen's constant. -/
private lemma esseenConstant_le_of_isAdmissible {C : ℝ} (hC : IsAdmissible C) :
    esseenConstant ≤ C := by
  have hs3 : 3 < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs4 : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [esseenConstant_eq]
  exact two_point_bound (by linarith) (by linarith) hC

/-- **Esseen's lower bound for the Berry–Esseen constant.** For a probability measure
$\mu$ on $\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, and let $\beta_3(\mu) = \int |x|^3 \, d\mu$. Let $C_0$ be
the optimal i.i.d. Berry–Esseen constant, the infimum of all real $C$ such that
$\Delta_n(\mu) \le C \beta_3(\mu) / \sqrt{n}$ for every integer $n \ge 1$ and every probability
measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment. Then
$(\sqrt{10} + 3)/(6\sqrt{2\pi}) \le C_0$.

Source: catalogue C19a, E1956 lower row; retained 2011 exact benchmark. -/
theorem esseen1956LowerBound_holds : esseen1956LowerBound :=
  le_csInf admissible_nonempty fun _ hC ↦ esseenConstant_le_of_isAdmissible hC

end BerryEsseenWanted
