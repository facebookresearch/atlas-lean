/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The remainder after a complete binary block in Vacca's series
-/

namespace VaccaBlocks
open Finset Filter Topology
private noncomputable def term (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Nat.log 2 n / n

private noncomputable def S (m : ℕ) : ℝ :=
  ∑ i ∈ range (2 ^ m), term i

private noncomputable def pair (t : ℕ) : ℝ :=
  1 / (2 * t : ℝ) - 1 / (2 * t + 1 : ℝ)

private noncomputable def block (A : ℕ) : ℝ :=
  ∑ t ∈ Ico A (2 * A), pair t

private noncomputable def err (t : ℕ) : ℝ :=
  1 / ((t : ℝ) * (t + 1) * (2 * t + 1))

private noncomputable def E (A : ℕ) : ℝ :=
  (1 / 4) * ∑ t ∈ Ico A (2 * A), err t

private noncomputable def L (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) / 2 ^ (m + 1)

private noncomputable def U (m : ℕ) : ℝ :=
  (3 * (m : ℝ) + 1) / (9 * 4 ^ m)

private lemma telescope (A n : ℕ) (_p : 0 < A) :
    ∑ i ∈ range n, (1 / ((A + i : ℕ) : ℝ) - 1 / ((A + i : ℕ) + 1 : ℝ)) =
      1 / (A : ℝ) - 1 / ((A + n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma exactBlock (A : ℕ) (p : 0 < A) : block A = 1 / (8 * (A : ℝ)) + E A := by
  have id (t : ℕ) (ht : 0 < t) :
    pair t = (1 / 4) * (1 / (t : ℝ) - 1 / (t + 1 : ℝ)) + (1 / 4) * err t := by
    unfold pair err; have z : (0 : ℝ) < t := by exact_mod_cast ht
    field_simp; ring
  unfold block E
  rw [sum_congr rfl (fun i hi => id i (p.trans_le (mem_Ico.mp hi).1)), sum_add_distrib, ←
    mul_sum, ← mul_sum]
  congr 1
  have eq :
    ∑ t ∈ Ico A (2 * A), (1 / (t : ℝ) - 1 / (t + 1 : ℝ)) =
      1 / (A : ℝ) - 1 / (2 * A : ℝ) := by
    rw [show 2 * A = A + A by omega, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]; convert telescope A A p using 1; push_cast; ring
  rw [eq]; have z : (0 : ℝ) < A := by exact_mod_cast p
  field_simp; ring

private lemma errBound (A : ℕ) (p : 0 < A) : 0 < E A ∧ E A < 1 / (16 * (A : ℝ) ^ 2) := by
  have z : (0 : ℝ) < A := by exact_mod_cast p
  have hb : ∀ i ∈ Ico A (2 * A), 0 < err i := by
    intro i hi; have s : (0 : ℝ) < i := by exact_mod_cast p.trans_le (mem_Ico.mp hi).1
    unfold err; positivity
  have non : (Ico A (2 * A)).Nonempty := ⟨A, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨mul_pos (by norm_num) (sum_pos hb non), ?_⟩
  have less :
    ∑ t ∈ Ico A (2 * A), err t <
      ∑ t ∈ Ico A (2 * A), (1 / (2 * A : ℝ)) * (1 / (t : ℝ) - 1 / (t + 1 : ℝ)) := by
    apply sum_lt_sum_of_nonempty non; intro i hi; have h := (mem_Ico.mp hi).1
    have v : (A : ℝ) ≤ i := by exact_mod_cast h
    have t : (0 : ℝ) < i := z.trans_le v; unfold err; field_simp
    nlinarith [mul_pos t (by linarith : 0 < (i : ℝ) + 1),
      mul_pos (show 0 < 2 * (i : ℝ) + 1 - 2 * A by linarith)
        (mul_pos t (by linarith : 0 < (i : ℝ) + 1))]
  rw [← mul_sum,
    show
      ∑ t ∈ Ico A (2 * A), (1 / (t : ℝ) - 1 / (t + 1 : ℝ)) = 1 / (A : ℝ) - 1 / (2 * A : ℝ)
      by
        rw [show 2 * A = A + A by omega, Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]; convert telescope A A p using 1; push_cast
        ring] at less
  unfold E
  calc
    _ < (1 / 4 : ℝ) * (1 / (2 * A) * (1 / (A : ℝ) - 1 / (2 * A))) :=
      mul_lt_mul_of_pos_left less (by norm_num)
    _ = _ := by field_simp; ring

private lemma pairSum (A n : ℕ) :
    ∑ i ∈ range (2 * n), term (2 * A + i) =
      ∑ i ∈ range n, (term (2 * (A + i)) + term (2 * (A + i) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [Nat.mul_add, Nat.add_assoc]; ring

private lemma increment (m : ℕ) :
    let A := 2 ^ m
    S (m + 2) - S (m + 1) = (m + 1 : ℕ) * block A := by
  intro A
  have eq : S (m + 2) = S (m + 1) + ∑ i ∈ range (2 * A), term (2 * A + i) := by
    unfold S
    rw [show 2 ^ (m + 2) = 2 ^ (m + 1) + 2 * A by dsimp [A]; ring, sum_range_add,
      show 2 ^ (m + 1) = 2 * A by dsimp [A]; ring]
  rw [eq, add_sub_cancel_left, pairSum, block, show 2 * A = A + A by omega,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
  apply sum_congr rfl; intro i hi; have l := mem_range.mp hi
  have p : 0 < A := pow_pos (by decide) _
  have a : 2 ^ (m + 1) ≤ 2 * (A + i) := by rw [pow_succ]; change A * 2 ≤ _; omega
  have b : 2 * (A + i) + 1 < 2 ^ (m + 1 + 1) := by
    rw [pow_succ, pow_succ]
    change _ < A * 2 * 2; omega
  have o := Nat.log_eq_of_pow_le_of_lt_pow a (by omega : 2 * (A + i) < 2 ^ (m + 1 + 1))
  have e := Nat.log_eq_of_pow_le_of_lt_pow (a.trans (Nat.le_succ ..)) b
  unfold term pair; rw [o, e, pow_succ (-1 : ℝ), pow_mul, neg_one_sq, one_pow]; push_cast
  ring

private lemma gaps (n : ℕ) :
    let m := n + 1
    0 < (S (m + 1) + L (m + 1)) - (S m + L m) ∧
      S (m + 1) + L (m + 1) + U (m + 1) < S m + L m + U m := by
  intro m; let A := 2 ^ n; have ap : 0 < A := pow_pos (by decide) _
  have de := increment n; change S (m + 1) - S m = (m : ℝ) * block A at de
  rw [exactBlock A ap] at de; obtain ⟨pos, lt⟩ := errBound A ap
  have l : L m - L (m + 1) = (m : ℝ) / (8 * A) := by
    dsimp [L, m, A]; push_cast
    simp only [pow_succ]; field_simp; ring
  have u : U m - U (m + 1) = (m : ℝ) / (16 * (A : ℝ) ^ 2) := by
    dsimp [U, m, A]
    push_cast
    rw [← pow_mul (2 : ℝ) n 2, mul_comm n 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    simp only [pow_succ]; field_simp; ring
  have mp : 0 < (m : ℝ) := by dsimp [m]; positivity
  rw [mul_add, mul_div_assoc', mul_one] at de; constructor
  · linarith [mul_pos mp pos]
  · have z := mul_lt_mul_of_pos_left lt mp; rw [mul_div_assoc', mul_one] at z; linarith

private lemma bounds (m : ℕ) (hm : 0 < m)
    (lim : Tendsto S atTop (𝓝 Real.eulerMascheroniConstant)) :
    L m < Real.eulerMascheroniConstant - S m ∧
      Real.eulerMascheroniConstant - S m < L m + U m := by
  have z (a b c : ℝ) (p : 1 < c) :
    Tendsto (fun n : ℕ => (a * n + b) / c ^ n) atTop (𝓝 0) := by
    have v := tendsto_pow_const_div_const_pow_of_one_lt 1 p
    have u := tendsto_pow_const_div_const_pow_of_one_lt 0 p
    simpa only [pow_one, pow_zero, mul_zero, add_zero, mul_add, ← mul_div_assoc, add_div,
      mul_one] using
      ((tendsto_const_nhds (x := a)).mul v).add ((tendsto_const_nhds (x := b)).mul u)
  have l : Tendsto L atTop (𝓝 0) := by
    convert z (1 / 2) (1 / 2) 2 (by norm_num) using 1
    funext n; dsimp [L]; rw [pow_succ]; ring
  have u : Tendsto U atTop (𝓝 0) := by
    convert z (1 / 3) (1 / 9) 4 (by norm_num) using 1
    funext n; dsimp [U]; ring
  let lft (n : ℕ) := S n + L n; let rgt (n : ℕ) := lft n + U n
  have ll : Tendsto lft atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [add_zero] using lim.add l
  have rr : Tendsto rgt atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [add_zero] using ll.add u
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have inc : StrictMono (fun n => lft (n + 1)) :=
    strictMono_nat_of_lt_succ
      (fun n => by have h := (gaps n).1; dsimp only [lft]; linarith)
  have dec : StrictAnti (fun n => rgt (n + 1)) :=
    strictAnti_nat_of_succ_lt (fun n => (gaps n).2)
  have low : lft (j + 1 + 1) ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto ll
      (Filter.eventually_atTop.mpr
        ⟨j + 2, fun n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          exact inc.monotone (show j + 1 ≤ k by omega)⟩)
  have hi : Real.eulerMascheroniConstant ≤ rgt (j + 1 + 1) :=
    le_of_tendsto rr
      (Filter.eventually_atTop.mpr
        ⟨j + 2, fun n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          exact dec.antitone (show j + 1 ≤ k by omega)⟩)
  have first : lft (j + 1) < Real.eulerMascheroniConstant :=
    (inc (Nat.lt_succ_self j)).trans_le low
  have second : Real.eulerMascheroniConstant < rgt (j + 1) :=
    hi.trans_lt (dec (Nat.lt_succ_self j))
  dsimp only [lft, rgt] at first second; constructor <;> linarith

private lemma finiteTail (m n : ℕ) :
    S (m + 1 + n) - S (m + 1) =
      ∑ j ∈ range n,
        ((m + j + 1 : ℕ) : ℝ) * ((1 : ℝ) / (8 * 2 ^ (m + j)) + E (2 ^ (m + j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]; have d := increment (m + n)
    change S (m + n + 2) - S (m + n + 1) = _ * block (2 ^ (m + n)) at d
    rw [exactBlock _ (pow_pos (by decide) _), Nat.cast_pow, Nat.cast_ofNat] at d
    rw [show m + 1 + (n + 1) = m + n + 2 by omega, show m + 1 + n = m + n + 1 by omega]
    linarith

private lemma sample : S 5 = 17406555326311 / 36100888223400 := by
  let x : ℚ := ∑ i ∈ range 32, (-1 : ℚ) ^ i * Nat.log 2 i / i
  have e : x = 17406555326311 / 36100888223400 := by decide +kernel
  have h : S 5 = (x : ℝ) := by dsimp [S, x, term]; push_cast; rfl
  rw [h, e]; norm_num

/-- **Dyadic remainders of Vacca’s series.**
Let $S_m=\sum_{1\le k<2^m}(-1)^k\lfloor\log_2 k\rfloor/k$. Pair even and
odd denominators in a complete block. For $A=2^{j-1}$ its unweighted sum is
$1/(8A)+E(A)$, where $E(A)=\tfrac14\sum_{A\le t<2A}1/[t(t+1)(2t+1)]$.
The exact contribution to the partial sum is $j(1/(8A)+E(A))$, and
$0<E(A)<1/(16A^2)$. In particular $S_5=17406555326311/36100888223400$.

Assume the dyadic partial sums converge to Euler’s constant, as follows
from Vacca’s series. Then, for every $m\ge1$, the error $\gamma-S_m$
exceeds $(m+1)/2^{m+1}$ by a quantity strictly between zero and
$(3m+1)/(9\cdot4^m)$. No limit assumption is needed for the finite
block identity.

Source: Jeffrey C. Lagarias, [Euler’s constant: Euler’s work and modern developments](https://arxiv.org/pdf/1303.1856#page=66),
§3.15, p. 66. The survey gives Vacca’s series. The block correction and
the two-sided remainder estimate are derived here. -/
public theorem dyadic_block_remainders_for_vaccas_euler_constant_series :
    let s (m : ℕ) : ℝ := ∑ k ∈ range (2 ^ m), (-1 : ℝ) ^ k * Nat.log 2 k / k
    let e (a : ℕ) : ℝ :=
      (1 / 4) * ∑ t ∈ Ico a (2 * a), 1 / ((t : ℝ) * (t + 1) * (2 * t + 1))
    (∀ a : ℕ,
        0 < a →
          (∑ t ∈ Ico a (2 * a), (1 / (2 * (t : ℝ)) - 1 / (2 * (t : ℝ) + 1))) =
              1 / (8 * a : ℝ) + e a ∧
            0 < e a ∧ e a < 1 / (16 * (a : ℝ) ^ 2)) ∧
      (∀ m n : ℕ,
          s (m + 1 + n) - s (m + 1) =
            ∑ j ∈ range n,
              ((m + j + 1 : ℕ) : ℝ) * (1 / (8 * 2 ^ (m + j) : ℝ) + e (2 ^ (m + j)))) ∧
        s 5 = 17406555326311 / 36100888223400 ∧
          (Tendsto s atTop (𝓝 Real.eulerMascheroniConstant) →
            ∀ m : ℕ,
              0 < m →
                ((m : ℝ) + 1) / 2 ^ (m + 1) < Real.eulerMascheroniConstant - s m ∧
                  Real.eulerMascheroniConstant - s m <
                    ((m : ℝ) + 1) / 2 ^ (m + 1) + (3 * (m : ℝ) + 1) / (9 * 4 ^ m)) := by
  intro _ _
  exact
    ⟨fun a h => ⟨exactBlock a h, errBound a h⟩, finiteTail, sample, fun lim m hm =>
      bounds m hm lim⟩


end VaccaBlocks
