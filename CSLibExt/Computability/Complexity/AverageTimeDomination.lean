/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.SingleTape.Comp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Distributional reductions and polynomial-on-average running time

Polynomial domination can make the expected target cost under the transported law much larger.
We divide the normalized target moment by the dominating polynomial in the output length.
That discounted weight has finite mean on the source. A smaller positive moment of the
composite clock then absorbs the removed length factor and the preprocessing time.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January
2007 web draft, Definition 15.4 and Theorem 15.7, pp. 273–274,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

@[expose] public section

namespace Cslib.Complexity.AverageTime

open Cslib.Turing
open scoped ENNReal NNReal

private def scale (x : List Bool) : ℝ≥0 := x.length + 1

private noncomputable def mean (μ : PMF (List Bool)) (w : List Bool → ℝ≥0) : ℝ≥0∞ := ∑' x, μ x * w x

/-- **Fractional-moment polynomial time on average.**
For a probability mass function $\mu$ on all finite bitstrings and a nonnegative integer step
bound $T(x)$, some exponent $a>0$ must make the mean of $T(x)^a/(1+|x|)$ finite. The empty
word has denominator one; on positive lengths this convention changes the weight by at most
a factor of two. This is not a bound on the mean of $T$ at each input length.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 15.4, p. 273,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses a finite expectation of
$t(x)^{1/c}/|x|$ for some $c>0$. Here $a=1/c$ and one is added to the denominator. -/
noncomputable def Average (μ : PMF (List Bool)) (T : List Bool → ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ (∑' x, μ x * (((T x : ℝ≥0) ^ a / (x.length + 1) : ℝ≥0) : ℝ≥0∞)) < ∞

private theorem mean_map (μ : PMF (List Bool)) (f : List Bool → List Bool) (u : List Bool → ℝ≥0) :
    mean (μ.map f) u = mean μ (u ∘ f) := by
  classical
  simp only [mean, PMF.map_apply, ← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [tsum_comm]; simp

private theorem mean_affine (μ : PMF (List Bool)) (w : List Bool → ℝ≥0) (K : ℝ≥0)
    (hw : mean μ w < ∞) : mean μ (fun x ↦ K * (1 + w x)) < ∞ := by
  have he : mean μ (fun x ↦ K * (1 + w x)) = K * (1 + mean μ w) := by
    simp only [mean, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
    simp_rw [mul_left_comm (μ _) (K : ℝ≥0∞), mul_add, mul_one]
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, μ.tsum_coe, mul_one]
  rw [he]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨by simp, hw⟩)

private theorem mean_discount (μ ν : PMF (List Bool)) (f : List Bool → List Bool)
    (u : List Bool → ℝ≥0)
    {K : ℝ≥0} {c : ℕ} (h : ∀ y, (μ.map f) y ≤ ((K * scale y ^ c : ℝ≥0) : ℝ≥0∞) * ν y)
    (hu : mean ν u < ∞) : mean μ (fun x ↦ u (f x) / scale (f x) ^ c) < ∞ := by
  let v (y : List Bool) := u y / scale y ^ c
  change mean μ (v ∘ f) < ∞
  rw [← mean_map]
  calc
    _ ≤ ∑' y, (K : ℝ≥0∞) * (ν y * u y) := by
      apply tsum_le_tsum; intro y
      refine (mul_le_mul_of_nonneg_right (h y) zero_le).trans_eq ?_
      have hc : K * scale y ^ c * v y = K * u y := by dsimp [v, scale]; field_simp
      calc
        _ = ν y * ((K * scale y ^ c * v y : ℝ≥0) : ℝ≥0∞) := by push_cast; ac_rfl
        _ = _ := by rw [hc, ENNReal.coe_mul]; ac_rfl
    _ = (K : ℝ≥0∞) * mean ν u := ENNReal.tsum_mul_left
    _ < _ := ENNReal.mul_lt_top ENNReal.coe_lt_top hu

private theorem from_envelope (μ : PMF (List Bool)) (T : List Bool → ℕ) {D : ℝ} (hD : 0 < D)
    (w : List Bool → ℝ≥0) (hw : mean μ w < ∞) (h : ∀ x, (T x : ℝ≥0) ≤ (scale x * w x) ^ D) :
    Average μ T := by
  refine ⟨D⁻¹, inv_pos.mpr hD, lt_of_le_of_lt (tsum_le_tsum fun x ↦ ?_) hw⟩
  apply mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr ?_) zero_le
  apply (div_le_iff₀ (by positivity : (0 : ℝ≥0) < x.length + 1)).mpr
  have h' := NNReal.rpow_le_rpow (h x) (inv_nonneg.mpr hD.le)
  simpa [NNReal.rpow_rpow_inv hD.ne', scale, mul_comm] using h'

-- An explicit pointwise upper bound by a power of one integrable weight, after discounting
-- the target by the possible polynomial increase in the transported probability.
private theorem absorb {x y v C r t : ℝ≥0} {a : ℝ} {b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : 1 ≤ x) (hC : 1 ≤ C) (hy : y ≤ C * x ^ b) (hr : r ≤ C * x ^ b)
    (hv : t ^ a = v * y ^ (c + 1)) :
    let D := max (b : ℝ) (((1 + b * (c + 1) : ℕ) : ℝ) * a⁻¹)
    r + t ≤ (x * (2 * C * (1 + v))) ^ D := by
  intro D
  let U := C * x * (1 + v)
  have h1 : 1 ≤ C * x := one_le_mul_of_one_le_of_one_le hC hx
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le h1 (by simp)
  have hvU : v ≤ U := by dsimp [U]; exact (show v ≤ 1 + v by simp).trans (le_mul_of_one_le_left' h1)
  have hc : C ≤ C ^ b := le_self_pow₀ hC hb.ne'
  have hB : C * x ^ b ≤ U ^ b := calc
    _ ≤ C ^ b * x ^ b := by gcongr
    _ = (C * x) ^ b := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left' (le_mul_of_one_le_right' (by simp)) _
  have hr' : r ≤ U ^ D := (hr.trans hB).trans <| by
    rw [← NNReal.rpow_natCast]; exact NNReal.rpow_le_rpow_of_exponent_le hU (le_max_left ..)
  let k := 1 + b * (c + 1)
  have ht : t ^ a ≤ U ^ k := calc
    _ = _ := hv
    _ ≤ U * (U ^ b) ^ (c + 1) := by gcongr; exact hy.trans hB
    _ = _ := by simp only [k, pow_add, pow_one, pow_mul]
  have ht' := NNReal.rpow_le_rpow ht (inv_nonneg.mpr ha.le)
  rw [NNReal.rpow_rpow_inv ha.ne', ← NNReal.rpow_natCast_mul] at ht'
  have htU := ht'.trans <| NNReal.rpow_le_rpow_of_exponent_le hU
    (show (k : ℝ) * a⁻¹ ≤ D from le_max_right ..)
  have hd1 : (1 : ℝ) ≤ D := (show (1 : ℝ) ≤ b by exact_mod_cast hb).trans (le_max_left ..)
  have htwo : (2 : ℝ≥0) ≤ 2 ^ D := by simpa using
    NNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0) ≤ 2) hd1
  calc
    _ ≤ U ^ D + U ^ D := add_le_add hr' htU
    _ = 2 * U ^ D := (two_mul _).symm
    _ ≤ 2 ^ D * U ^ D := by gcongr
    _ = _ := by rw [← NNReal.mul_rpow]; congr 1; dsimp [U]; ring

private theorem poly_bound (p : Polynomial ℕ) : ∃ C b : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ b := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨C, b, h⟩ := ih; obtain ⟨D, c, g⟩ := jh
    refine ⟨C + D, max b c, fun n ↦ ?_⟩
    rw [Polynomial.eval_add, Nat.add_mul]
    exact Nat.add_le_add
      ((h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
      ((g n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))))
  | monomial b C =>
    exact ⟨C, b, fun n ↦ by simpa using Nat.mul_le_mul_left C (Nat.pow_le_pow_left n.le_succ b)⟩

/-- **Polynomial-on-average decisions survive dominated reductions.**
Let $\mu,\nu$ be laws on finite binary words, and let a polynomial-time deterministic single-tape
machine compute $f$ with $L_1(x)=L_2(f(x))$. Suppose the transported mass of every $y$ is at
most $K(1+|y|)^c\nu(y)$ for a finite nonnegative $K$ and a natural $c$. A target machine must
halt correctly on every $y$ in some $T(y)$ steps, where for some $a>0$ the $\nu$-mean of
$T(y)^a/(1+|y|)$ is finite. Then an ordinary single-tape machine halts correctly on every
source word with a bound satisfying the same finite-moment criterion under $\mu$, possibly
with a smaller positive exponent. Output is the one-bit word containing the decision.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 15.7, printed p. 274,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source asserts transfer of polynomial
average time for reductions of Definition 15.6, including polynomial domination and a polynomial
lower length balance. Here the actual tape run bounds the output length from above; the lower
balance is unnecessary, and the denominator $1+|x|$ handles the empty word. -/
theorem dominated_reduction {μ ν : PMF (List Bool)} {L₁ L₂ : List Bool → Bool}
    {f : List Bool → List Bool} (R : SingleTapeTM.PolyTimeComputable f) (hL : ∀ x, L₁ x = L₂ (f x))
    {K : ℝ≥0} {c : ℕ} (hdom : ∀ y, (μ.map f) y ≤ ((K * (y.length + 1) ^ c : ℝ≥0) : ℝ≥0∞) * ν y)
    (M : SingleTapeTM Bool) (T : List Bool → ℕ) (hM : ∀ y, M.OutputsWithinTime y [L₂ y] (T y))
    (hav : Average ν T) :
    ∃ (N : SingleTapeTM Bool) (S : List Bool → ℕ), (∀ x, N.OutputsWithinTime x [L₁ x] (S x)) ∧
      Average μ S := by
  refine ⟨SingleTapeTM.compComputer R.tm M, fun x ↦ R.timeBound x.length + T (f x), ?_, ?_⟩
  · intro x; rw [hL]; exact (R.outputsFunInTime x).compComputer (hM _)
  obtain ⟨a, ha, hmean⟩ := hav
  obtain ⟨C, b, hb⟩ := poly_bound R.poly
  let u (y : List Bool) := (T y : ℝ≥0) ^ a / scale y
  have hu : mean ν u < ∞ := hmean
  let v (x : List Bool) := u (f x) / scale (f x) ^ c
  have hv : mean μ v < ∞ := mean_discount μ ν f u hdom hu
  let C' : ℝ≥0 := C + 2
  let D := max ((b + 1 : ℕ) : ℝ) (((1 + (b + 1) * (c + 1) : ℕ) : ℝ) * a⁻¹)
  have hD : 0 < D := lt_of_lt_of_le (by positivity : (0 : ℝ) < (b + 1 : ℕ)) (le_max_left ..)
  apply from_envelope μ _ hD (fun x ↦ (2 * C') * (1 + v x)) (mean_affine μ v _ hv)
  intro x
  have ht := (R.bounds x.length).trans (hb x.length)
  have hl := R.tm.output_length_le_input_length_add_time _ _ _ (R.outputsFunInTime x)
  let l := x.length + 1
  have hl' : (f x).length + 1 ≤ (C + 2) * l ^ (b + 1) := by
    have h₁ : l ≤ l ^ (b + 1) := Nat.le_self_pow (by omega) _
    have h₂ : C * l ^ b ≤ C * l ^ (b + 1) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by dsimp [l]; omega) b.le_succ)
    have h₃ : 1 ≤ l ^ (b + 1) := Nat.one_le_pow _ _ (by dsimp [l]; omega)
    dsimp [l] at *; rw [Nat.add_mul]; omega
  have hr : R.timeBound x.length ≤ (C + 2) * l ^ (b + 1) := by
    refine ht.trans (Nat.mul_le_mul (by omega) ?_)
    exact Nat.pow_le_pow_right (by omega) b.le_succ
  rw [Nat.cast_add]
  have hy : scale (f x) ≤ C' * scale x ^ (b + 1) := by
    dsimp only [scale, C']; exact_mod_cast hl'
  have hpre : (R.timeBound x.length : ℝ≥0) ≤ C' * scale x ^ (b + 1) := by
    dsimp only [scale, C']; exact_mod_cast hr
  apply absorb ha (Nat.zero_lt_succ b) (by simp [scale]) (by
    dsimp only [C']; exact_mod_cast (show 1 ≤ C + 2 by omega)) hy hpre
  dsimp [v, u, scale]; field_simp; ring

end Cslib.Complexity.AverageTime
