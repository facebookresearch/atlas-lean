/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The forward difference on Meixner-weighted sequence spaces -/

public noncomputable section
namespace Meixner
open Finset Real Set

/-- **Meixner weight.** For $0<c<1$ and $\beta>0$, the weight at $k\ge0$ is
$w_k=(\beta)_kc^k/k!$, where $(\beta)_k=\beta(\beta+1)\cdots(\beta+k-1)$ and $(\beta)_0=1$.

Source: D. K. Dimitrov and G. P. Nikolov, *A discrete weighted Markov–Bernstein inequality for
sequences and polynomials*, Journal of Mathematical Analysis and Applications 493 (2021), 124522,
[DOI](https://doi.org/10.1016/j.jmaa.2020.124522), read in
[arXiv:2007.04061v1](https://arxiv.org/pdf/2007.04061v1), §1, (1.4), p. 3. -/
@[expose] def weight (c β : ℝ) (k : ℕ) := (ascPochhammer ℝ k).eval β * c ^ k / k.factorial

/-- **Meixner sequence norm.** For $0<c<1$, $\beta>0$ and a real sequence $f$ with finite
weighted square sum, $\|f\|_{c,\beta}=(\sum_{k\ge0}(\beta)_k c^k f(k)^2/k!)^{1/2}$.

Source: D. K. Dimitrov and G. P. Nikolov, *A discrete weighted Markov–Bernstein inequality for
sequences and polynomials*, Journal of Mathematical Analysis and Applications 493 (2021), 124522,
[DOI](https://doi.org/10.1016/j.jmaa.2020.124522), read in
[arXiv:2007.04061v1](https://arxiv.org/pdf/2007.04061v1), §1, (1.4)–(1.5) and Theorem 1.3, p. 3. -/
@[expose] def seqNorm (c β : ℝ) (f : ℕ → ℝ) := √(∑' k, weight c β k * f k ^ 2)

private lemma weight_pos {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (k : ℕ) : 0 < weight c β k :=
  div_pos (mul_pos (ascPochhammer_pos k β hb) (pow_pos hc k)) (by positivity)
private lemma weight_one {c : ℝ} (k : ℕ) : weight c 1 k = c ^ k := by
  simp [weight, Nat.factorial_ne_zero]
private lemma ratio {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (k : ℕ) :
    (c * min 1 β) * weight c β k ≤ weight c β (k + 1) := by
  have h : (k + 1 : ℕ) * min 1 β ≤ β + (k : ℝ) := by
    push_cast; rcases le_total 1 β with b | b
    · rw [min_eq_left b]; linarith
    · rw [min_eq_right b]; nlinarith only [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr b)]
  have recu : weight c β (k + 1) * (k + 1 : ℕ) = weight c β k * c * (β + k) := by
    rw [weight, weight, ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ]
    push_cast; field_simp
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < (k + 1 : ℕ) by positivity)).mp
  rw [recu]; nlinarith only [mul_le_mul_of_nonneg_left h (mul_pos (weight_pos hc hb k) hc).le]

private lemma young {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    (y - x) ^ 2 ≤ (1 + s) * y ^ 2 + (1 + 1 / s) * x ^ 2 := by
  have eq : (1 + s) * y ^ 2 + (1 + 1 / s) * x ^ 2 - (y - x) ^ 2 = (s * y + x) ^ 2 / s := by
    field_simp; ring
  exact sub_nonneg.mp (eq ▸ div_nonneg (sq_nonneg _) hs.le)

/-- **Meixner-weighted forward-difference inequality.** Let $0<c<1$, $\beta>0$, and suppose
$\sum_{k\ge0}w_k f(k)^2$ is finite for $w_k=(\beta)_kc^k/k!$. Then
$\Delta f(k)=f(k+1)-f(k)$ also has finite weighted square sum, and
$\|\Delta f\|_{c,\beta}\le(1+1/\sqrt{c\min(1,\beta)})\|f\|_{c,\beta}$.

Source: D. K. Dimitrov and G. P. Nikolov, *A discrete weighted Markov–Bernstein inequality for
sequences and polynomials*, Journal of Mathematical Analysis and Applications 493 (2021), 124522,
[DOI](https://doi.org/10.1016/j.jmaa.2020.124522), read in
[arXiv:2007.04061v1](https://arxiv.org/pdf/2007.04061v1), Theorem 1.3 (1.10)–(1.11), pp. 3–4,
and §2, proof on p. 4. -/
theorem forwardDifference_bound {c β : ℝ} (hc : c ∈ Set.Ioo 0 1) (hb : 0 < β) (f : ℕ → ℝ)
    (hf : Summable fun k ↦ weight c β k * f k ^ 2) :
    Summable (fun k ↦ weight c β k * (f (k + 1) - f k) ^ 2) ∧
      seqNorm c β (fun k ↦ f (k + 1) - f k) ≤ (1 + 1 / √(c * min 1 β)) * seqNorm c β f := by
  let s := √(c * min 1 β); have hs : 0 < s := sqrt_pos.mpr (mul_pos hc.1 (lt_min zero_lt_one hb))
  have sqs : s ^ 2 = c * min 1 β := sq_sqrt (mul_pos hc.1 (lt_min zero_lt_one hb)).le
  let A (k : ℕ) := weight c β k * f k ^ 2
  let D (k : ℕ) := weight c β k * (f (k + 1) - f k) ^ 2
  let V := (1 + s) / s ^ 2; let K := 1 + 1 / s
  have vp : 0 < V := div_pos (by linarith) (sq_pos_of_pos hs)
  have kp : 0 < K := by dsimp [K]; positivity
  have a0 (k) : 0 ≤ A k := mul_nonneg (weight_pos hc.1 hb k).le (sq_nonneg _)
  have d0 (k) : 0 ≤ D k := mul_nonneg (weight_pos hc.1 hb k).le (sq_nonneg _)
  have dom (k) : D k ≤ V * A (k + 1) + K * A k := by
    have r := ratio hc.1 hb k; rw [← sqs] at r
    have h := mul_le_mul_of_nonneg_right r (sq_nonneg (f (k + 1)))
    have hi := mul_le_mul_of_nonneg_left h vp.le
    have eq : V * s ^ 2 = 1 + s := by dsimp [V]; field_simp
    have j := mul_le_mul_of_nonneg_left (young hs (f k) (f (k + 1))) (weight_pos hc.1 hb k).le
    have vi : (1 + s) * (weight c β k * f (k + 1) ^ 2) ≤
        V * (weight c β (k + 1) * f (k + 1) ^ 2) := calc
      _ = V * (s ^ 2 * weight c β k * f (k + 1) ^ 2) := by rw [← eq]; ring
      _ ≤ _ := hi
    dsimp only [D, A, K] at *; nlinarith only [j, vi]
  have tail : Summable (fun k ↦ A (k + 1)) := (summable_nat_add_iff 1).mpr hf
  have big := (tail.mul_left V).add (hf.mul_left K)
  have hd : Summable D := Summable.of_nonneg_of_le d0 dom big
  have en : (∑' k, A (k + 1)) ≤ ∑' k, A k := by
    have h := hf.sum_add_tsum_nat_add 1
    change (∑ k ∈ range 1, A k) + (∑' k, A (k + 1)) = ∑' k, A k at h
    simp only [sum_range_one] at h; linarith [a0 0]
  have cmp := hd.tsum_le_tsum dom big
  rw [Summable.tsum_add (tail.mul_left V) (hf.mul_left K), tsum_mul_left, tsum_mul_left] at cmp
  have const : V + K = K ^ 2 := by dsimp [V, K]; field_simp; ring
  have bound : ∑' k, D k ≤ K ^ 2 * ∑' k, A k := calc
    _ ≤ _ := cmp
    _ ≤ V * (∑' k, A k) + K * ∑' k, A k := add_le_add (mul_le_mul_of_nonneg_left en vp.le) le_rfl
    _ = _ := by rw [← add_mul, const]
  refine ⟨hd, ?_⟩
  change √(∑' k, D k) ≤ K * √(∑' k, A k)
  rw [← sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg kp.le (sqrt_nonneg _)), mul_pow,
    sq_sqrt (tsum_nonneg d0), sq_sqrt (tsum_nonneg a0)]; exact bound

-- Finite alternating blocks lose only the final jump to zero.
private def block (s : ℝ) (N k : ℕ) := if k ≤ N then (-1 / s) ^ k else 0
private lemma block_data {c : ℝ} (hc : 0 < c) (N : ℕ) :
    let s := √c; let f := block s N; let K := 1 + 1 / s
    HasSum (fun k ↦ weight c 1 k * f k ^ 2) (N + 1 : ℕ) ∧
      HasSum (fun k ↦ weight c 1 k * (f (k + 1) - f k) ^ 2) ((N : ℝ) * K ^ 2 + 1) := by
  let s := √c; let K := 1 + 1 / s; let f := block s N
  have hs : 0 < s := sqrt_pos.mpr hc
  have s2 : s ^ 2 = c := sq_sqrt hc.le
  have one (i : ℕ) : c ^ i * ((-1 / s) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm i, pow_mul, ← mul_pow]
    rw [show c * (-1 / s) ^ 2 = 1 by rw [← s2]; field_simp, one_pow]
  have on (i : ℕ) (hi : i ≤ N) : weight c 1 i * f i ^ 2 = 1 := by
    simp only [weight_one, f, block, ite_eq_left hi]; exact one i
  have interior (i : ℕ) (hi : i < N) : weight c 1 i * (f (i + 1) - f i) ^ 2 = K ^ 2 := by
    rw [weight_one]; simp only [f, block, ite_eq_left (Nat.succ_le_of_lt hi), ite_eq_left hi.le,
      pow_succ (-1 / s) i]
    rw [show (-1 / s) ^ i * (-1 / s) - (-1 / s) ^ i = (-1 / s) ^ i * (-K) by dsimp [K]; ring,
      mul_pow, ← mul_assoc, one]; ring
  have edge : weight c 1 N * (f (N + 1) - f N) ^ 2 = 1 := by
    rw [weight_one]; simp only [f, block, ite_eq_right (Nat.not_succ_le_self N), ite_eq_left le_rfl,
      zero_sub, neg_sq]; exact one N
  constructor
  · have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
      (s := range (N + 1)) (f := fun k ↦ weight c 1 k * f k ^ 2)
      (fun k hk ↦ by have lt : N < k := by simpa using hk
                     simp [f, block, not_le.mpr lt])
    convert h using 1
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun i hi ↦ on i (mem_range_succ_iff.mp hi))]; simp
  · let d := fun k ↦ weight c 1 k * (f (k + 1) - f k) ^ 2
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
      (s := range (N + 1)) (f := d) (fun k hk ↦ by
      have lt : N < k := by simpa using hk
      simp only [d, f, block, ite_eq_right (not_le.mpr lt),
        ite_eq_right (show ¬ k + 1 ≤ N by omega),
        sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero])
    convert h using 1; rw [sum_range_succ]; change _ = (∑ i ∈ range N, d i) + _
    rw [sum_congr rfl (g := fun _ ↦ K ^ 2) (fun i hi ↦ interior i (Finset.mem_range.mp hi)),
      show d N = 1 from edge]; simp [K, s]

/-- **Sharpness for the geometric weight.** Fix $0<c<1$. For each $C<1+1/\sqrt c$ there is a
finitely supported real sequence $f$ with positive $c^k$-weighted norm such that
$\|\Delta f\|_{c,1}>C\|f\|_{c,1}$, where $\Delta f(k)=f(k+1)-f(k)$.

Source: D. K. Dimitrov and G. P. Nikolov, *A discrete weighted Markov–Bernstein inequality for
sequences and polynomials*, Journal of Mathematical Analysis and Applications 493 (2021), 124522,
[DOI](https://doi.org/10.1016/j.jmaa.2020.124522), read in
[arXiv:2007.04061v1](https://arxiv.org/pdf/2007.04061v1), Theorem 1.3(i), p. 3, and §2, p. 5,
for sharpness and the finitely supported alternating sequences. -/
theorem forwardDifference_sharp {c : ℝ} (hc : c ∈ Set.Ioo 0 1) {C : ℝ} (hC : C < 1 + 1 / √c) :
    ∃ (f : ℕ → ℝ) (N : ℕ), (∀ k > N, f k = 0) ∧ Summable (fun k ↦ weight c 1 k * f k ^ 2) ∧
      0 < seqNorm c 1 f ∧ C * seqNorm c 1 f < seqNorm c 1 (fun k ↦ f (k + 1) - f k) := by
  let K := 1 + 1 / √c; let T := max C 0
  have hs : 0 < √c := sqrt_pos.mpr hc.1
  have kp : 0 < K := by dsimp [K]; positivity
  have tk : T < K := max_lt hC kp; have tp : 0 ≤ T := le_max_right ..
  have gap : 0 < K ^ 2 - T ^ 2 := sub_pos.mpr ((sq_lt_sq₀ tp kp.le).mpr tk)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K ^ 2 - 1) / (K ^ 2 - T ^ 2))
  have ⟨input, output⟩ := block_data hc.1 N
  let f := block (√c) N
  have normF : seqNorm c 1 f = √((N : ℝ) + 1) := by
    rw [seqNorm, input.tsum_eq, Nat.cast_add, Nat.cast_one]
  have normD : seqNorm c 1 (fun k ↦ f (k + 1) - f k) = √((N : ℝ) * K ^ 2 + 1) := by
    rw [seqNorm, output.tsum_eq]
  refine ⟨f, N, fun i hi ↦ by simp [f, block, not_le.mpr hi], input.summable,
    normF ▸ sqrt_pos.mpr (by positivity), ?_⟩
  rw [normF, normD]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 0) (sqrt_nonneg _))
  rw [← sq_lt_sq₀ (mul_nonneg tp (sqrt_nonneg _)) (sqrt_nonneg _), mul_pow,
    sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have h := (div_lt_iff₀ gap).mp hN; nlinarith only [h, gap]

end Meixner
