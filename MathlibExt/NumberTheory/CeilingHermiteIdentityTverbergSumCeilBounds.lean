/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Sharp bounds for Tverberg's floor and ceiling sums

For tuples of length at least two, a shift of the integer numerator reduces the ceiling sum
at a positive modulus to the round-half-up sum. The zero modulus gives zero. When every
coordinate is `r > 0`, the modulus is `2 * r`, and the shift is `0` or `r`, every argument is a
half-integer, so no shift is needed to transfer the equality cases.

An integer-grid shift transfers the ceiling bounds to the floor sum under the same length
condition, including modulus zero. For the constant tuples above, the corresponding
half-integer shift interchanges the two extremizers, using periodicity in the shift.

For two integer coordinates, the sum of the ceiling version over shifts `1, …, K` is
between zero and `⌊m/2⌋` for every natural modulus `m` and tail length `K`. Periodicity
reduces the coordinates and the length to residues, and the four sums of ceilings are
computed by counting the terms past each ceiling threshold. At coordinates `(r, r)`
and modulus `2 * r` for natural `r`, the full period sums to zero and the first `r`
terms sum to `r`. At zero modulus or length the sum is zero.

For tuples of length at least two, Theorem 8 of the INTEGERS article bounds the tail by the
pointwise bound times `⌊m/2⌋`: use the shorter of the prefix and its complement in a full period.
For the sharp constant tuple the summands agree throughout the first half-period.

## References

* Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
  *Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
  Functions*, INTEGERS 25 (2025), Article A45, pp. 1–37, Theorem 4 (pp. 24–25).
  https://math.colgate.edu/~integers/z45/z45.pdf
  The two-coordinate ceiling tail bounds are Theorem 7 (pp. 28–30), using the periodicity
  and vanishing results of Lemma 7 as formalized in
  `MathlibExt.NumberTheory.TverbergSumPeriodic`. The tail bounds for tuples of length at least two
  are Theorem 8 of the same article (pp. 30–34).
* The proof of the pointwise bounds uses `tverbergSum_round_bounds` (Theorem 5, pp. 26–27) from
  `MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds` and
  `floor_ceil_div_add_half` (Lemma 8, p. 13) from `MathlibExt.Algebra.Order.Floor.HalfShift`.

* Kritkhajohn Onphaeng and Prapanpong Pongsriiam, *Jacobsthal and Jacobsthal-Lucas Numbers and
  Sums Introduced by Jacobsthal and Tverberg*, Journal of Integer Sequences 20 (2017), Article
  17.3.6, pp. 1–20, Theorem 8 (p. 11). This is restated as Lemma 4 (p. 9) of the INTEGERS article
  above. https://cs.uwaterloo.ca/journals/JIS/VOL20/Pongsriiam/pong11.pdf
-/

namespace MetaMathlibExt

/-- **Tverberg's sum of a constant tuple.** For any rounding function `F`, constant integer
coordinate `a`, natural modulus `m` and integer shift `k`, the contribution of subsets of size `j`
is the term at numerator `k + j * a` weighted by the sign and the binomial coefficient. -/
public theorem tverbergSum_const_eq_sum (ℓ : ℕ) (F : ℝ → ℤ) (a : ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum F (fun _ : Fin ℓ => a) m k =
      ∑ j ∈ Finset.range (ℓ + 1), (ℓ.choose j : ℤ) *
        ((-1) ^ (ℓ - j) * F (((k + (j : ℤ) * a : ℤ) : ℝ) / m)) := by
  unfold tverbergSum
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_powersetCard j (Finset.univ : Finset (Fin ℓ))
      (fun d => (-1 : ℤ) ^ (ℓ - d) * F (((k + (d : ℤ) * a : ℤ) : ℝ) / m)))

-- On the grid of integer numerators, shifting by `1 - m` absorbs the change of rounding.
private theorem floor_div_eq_ceil_grid (z : ℤ) {m : ℕ} (hm : 0 < m) :
    ⌊(z : ℝ) / m⌋ = ⌈((z + 1 - (m : ℤ) : ℤ) : ℝ) / m⌉ := by
  rw [Int.floor_div_natCast, Int.floor_intCast, eq_comm, Int.ceil_eq_iff]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hl := Int.emod_nonneg z hmZ.ne'
  have hu := Int.emod_lt_of_pos z hmZ
  have h := Int.ediv_mul_add_emod z (m : ℤ)
  refine ⟨(lt_div_iff₀ hmR).2 ?_, (div_le_iff₀ hmR).2 ?_⟩
  · exact_mod_cast (show (z / (m : ℤ) - 1) * m < z + 1 - m by rw [sub_mul, one_mul]; omega)
  · exact_mod_cast (show z + 1 - (m : ℤ) ≤ z / (m : ℤ) * m by omega)

private theorem ceil_div_eq_round_shift (A : ℤ) {m : ℕ} (hm : 0 < m) :
    ⌈(A : ℝ) / m⌉ = round (((A + ((m - 1) / 2 : ℕ) : ℤ) : ℝ) / m) := by
  have hshift : (m - 1) / 2 + m / 2 = m - 1 := by omega
  rw [round_eq, (floor_ceil_div_add_half _ m hm).1, add_assoc, ← Nat.cast_add, hshift,
    floor_div_eq_ceil_grid _ hm]
  rw [show A + ((m - 1 : ℕ) : ℤ) + 1 - m = A by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    omega]

private theorem tverbergSum_ceil_eq_round_shift {ℓ : ℕ} (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum Int.ceil a m k = tverbergSum round a m (k + ((m - 1) / 2 : ℕ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [tverbergSum]
  unfold tverbergSum
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [ceil_div_eq_round_shift _ (Nat.pos_of_ne_zero hm), add_right_comm k]

private theorem const_argument_div (r : ℕ) (hr : 0 < r) (c : ℤ) (j : ℕ) :
    (↑(c * (r : ℤ) + (j : ℤ) * r) : ℝ) / ↑(2 * r : ℕ) = (↑(c + (j : ℤ)) : ℝ) / 2 := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [← add_mul, mul_div_mul_right _ _ hrR]

private theorem tverbergSum_const_ceil_eq_round (ℓ r : ℕ) (hr : 0 < r) (c : ℤ) :
    tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) (c * r) =
      tverbergSum round (fun _ : Fin ℓ => (r : ℤ)) (2 * r) (c * r) := by
  rw [tverbergSum_const_eq_sum, tverbergSum_const_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hhalf : ⌈(↑(c + (j : ℤ)) : ℝ) / 2⌉ = round ((↑(c + (j : ℤ)) : ℝ) / 2) := by
    simpa using (ceil_div_eq_round_shift (c + j) (m := 2) (by decide))
  rw [const_argument_div r hr c j, hhalf]

/-- **Sharp bounds for Tverberg's ceiling sum.** Let $\ell \ge 2$ and let $F = \lceil \cdot \rceil$.
For integers $a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then $-2^{\ell-2} \le f(a, m, k) \le 2^{\ell-2}$ for
all such $a$, $m$ and $k$. Both bounds are attained: for every integer $r \ge 1$, if $a_i = r$
for all $i$ and $m = 2r$, then $f(a, m, 0) = (-1)^{\ell+1} 2^{\ell-2}$ and
$f(a, m, r) = (-1)^{\ell} 2^{\ell-2}$.

The paper states the equality cases separately for odd and even $\ell$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 4. -/
public theorem tverbergSum_ceil_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ),
      -2 ^ (ℓ - 2) ≤ tverbergSum Int.ceil a m k ∧ tverbergSum Int.ceil a m k ≤ 2 ^ (ℓ - 2)) ∧
      ∀ r : ℕ, 0 < r →
        tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) 0 = (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2) ∧
          tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r = (-1) ^ ℓ * 2 ^ (ℓ - 2) := by
  obtain ⟨bounds, sharp⟩ := tverbergSum_round_bounds hℓ
  constructor
  · intro a m k
    rw [tverbergSum_ceil_eq_round_shift]
    exact bounds a m _
  · intro r hr
    have h₀ := tverbergSum_const_ceil_eq_round ℓ r hr 0
    have h₁ := tverbergSum_const_ceil_eq_round ℓ r hr 1
    simp only [zero_mul] at h₀
    simp only [one_mul] at h₁
    rw [h₀, h₁]
    exact sharp r hr

private theorem tverbergSum_floor_eq_ceil_shift {ℓ : ℕ} (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum Int.floor a m k = tverbergSum Int.ceil a m (k + 1 - m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [tverbergSum]
  unfold tverbergSum
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [floor_div_eq_ceil_grid _ (Nat.pos_of_ne_zero hm)]
  rw [show (k + ∑ i ∈ T, a i) + 1 - (m : ℤ) = (k + 1 - m) + ∑ i ∈ T, a i by ring]

-- The constant tuples at shifts divisible by `r` lie on the half-integer grid.
private theorem tverbergSum_const_floor_eq_ceil (ℓ r : ℕ) (hr : 0 < r) (c : ℤ) :
    tverbergSum Int.floor (fun _ : Fin ℓ => (r : ℤ)) (2 * r) (c * r) =
      tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) ((c - 1) * r) := by
  rw [tverbergSum_const_eq_sum, tverbergSum_const_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : c + (j : ℤ) + 1 - (↑(2 : ℕ) : ℤ) = (c - 1) + j := by omega
  have h := floor_div_eq_ceil_grid (c + j) (m := 2) (by decide)
  rw [harg] at h
  have hhalf : ⌊(↑(c + (j : ℤ)) : ℝ) / 2⌋ = ⌈(↑((c - 1) + (j : ℤ)) : ℝ) / 2⌉ := by
    simpa using h
  rw [const_argument_div r hr c j, const_argument_div r hr (c - 1) j, hhalf]

/-- **Sharp bounds for Tverberg's floor sum.** Let $\ell \ge 2$ and let $F = \lfloor \cdot \rfloor$.
For integers $a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then $-2^{\ell-2} \le f(a, m, k) \le 2^{\ell-2}$ for
all such $a$, $m$ and $k$. Both bounds are attained: for every integer $r \ge 1$, if $a_i = r$
for all $i$ and $m = 2r$, then $f(a, m, 0) = (-1)^{\ell} 2^{\ell-2}$ and
$f(a, m, r) = (-1)^{\ell+1} 2^{\ell-2}$.

This bound is due to Onphaeng and Pongsriiam. The paper states the equality cases separately for
odd and even $\ell$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Lemma 4. -/
public theorem tverbergSum_floor_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ),
      -2 ^ (ℓ - 2) ≤ tverbergSum Int.floor a m k ∧ tverbergSum Int.floor a m k ≤ 2 ^ (ℓ - 2)) ∧
      ∀ r : ℕ, 0 < r →
        tverbergSum Int.floor (fun _ : Fin ℓ => (r : ℤ)) (2 * r) 0 = (-1) ^ ℓ * 2 ^ (ℓ - 2) ∧
          tverbergSum Int.floor (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r = (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2)
    := by
  obtain ⟨bounds, sharp⟩ := tverbergSum_ceil_bounds hℓ
  constructor
  · intro a m k
    rw [tverbergSum_floor_eq_ceil_shift]
    exact bounds a m _
  · intro r hr
    have h₀ := tverbergSum_const_floor_eq_ceil ℓ r hr 0
    have h₁ := tverbergSum_const_floor_eq_ceil ℓ r hr 1
    simp only [zero_mul, zero_sub, neg_one_mul] at h₀
    simp only [one_mul, sub_self, zero_mul] at h₁
    have hperiod := (tverbergSum_periodic hℓ Int.ceil (by simp)
      (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r ⟨0, by omega⟩ (-1)).2
    rw [show (r : ℤ) + -1 * (↑(2 * r : ℕ) : ℤ) = -(r : ℤ) by push_cast; ring] at hperiod
    rw [h₀, hperiod, h₁]
    exact ⟨(sharp r hr).2, (sharp r hr).1⟩

open Finset

-- Over a period the ceiling steps from 1 to 2 just past `m - u`.
private theorem sum_ceil_Icc_shift {m K : ℕ} (hm : 0 < m) (hK : K ≤ m) (u : ℤ)
    (hu : 0 ≤ u) (hum : u < m) :
    (∑ k ∈ Icc 1 K, ⌈((k + u : ℤ) : ℝ) / m⌉) = K + max 0 ((K : ℤ) + u - m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hceil (z t : ℤ) (hlt : (t - 1) * (m : ℤ) < z) (hle : z ≤ t * (m : ℤ)) :
      ⌈(z : ℝ) / m⌉ = t := by
    exact Int.ceil_eq_iff.mpr ⟨(lt_div_iff₀ hmR).mpr (by exact_mod_cast hlt),
      (div_le_iff₀ hmR).mpr (by exact_mod_cast hle)⟩
  induction K with
  | zero => simp [max_eq_left (show u - (m : ℤ) ≤ 0 by omega)]
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1) _, ih (by omega)]
    by_cases h : (K : ℤ) + 1 + u ≤ m
    · rw [hceil ((↑(K + 1) : ℤ) + u) 1 (by omega) (by omega)]
      push_cast
      rw [max_eq_left (by omega), max_eq_left (by omega)]
      omega
    · rw [hceil ((↑(K + 1) : ℤ) + u) 2 (by omega) (by omega)]
      push_cast
      rw [max_eq_right (by omega), max_eq_right (by omega)]
      omega

-- Translation by one modulus adds one to each ceiling, even for negative numerators.
private theorem ceil_add_modulus {m : ℕ} (hm : 0 < m) (z : ℤ) :
    ⌈((z + (m : ℤ) : ℤ) : ℝ) / m⌉ = ⌈(z : ℝ) / m⌉ + 1 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Int.cast_add, Int.cast_natCast, add_div, div_self hmR, Int.ceil_add_one]

-- The unshifted ceiling contributes `K`; the three shifted ceilings contribute these ramps.
private theorem tverbergTailSum_ceil_two_eq_ramps {a b : ℤ} {m K : ℕ}
    (hm : 0 < m) (hK : K ≤ m) (ha : 0 ≤ a) (ham : a < m) (hb : 0 ≤ b) (hbm : b < m) :
    (∑ k ∈ Icc 1 K, tverbergSum Int.ceil ![a, b] m k) =
      (if a + b < m then max 0 ((K : ℤ) + a + b - m)
        else (K : ℤ) + max 0 ((K : ℤ) + a + b - 2 * m)) -
        max 0 ((K : ℤ) + a - m) - max 0 ((K : ℤ) + b - m) := by
  have h0 : (∑ k ∈ Icc 1 K, ⌈(k : ℝ) / m⌉) = (K : ℤ) := by
    simpa [max_eq_left (show (K : ℤ) - (m : ℤ) ≤ 0 by omega)] using
      sum_ceil_Icc_shift hm hK 0 le_rfl (by omega)
  simp only [tverbergSum_two, sum_add_distrib, sum_sub_distrib, Int.cast_natCast]
  rw [h0, sum_ceil_Icc_shift hm hK a ha ham, sum_ceil_Icc_shift hm hK b hb hbm]
  by_cases hab : a + b < (m : ℤ)
  · simp only [ite_eq_left hab, add_assoc (↑_ : ℤ) a b]
    rw [sum_ceil_Icc_shift hm hK (a + b) (add_nonneg ha hb) hab]
    ring
  · have hsum : (∑ k ∈ Icc 1 K, ⌈((k + a + b : ℤ) : ℝ) / m⌉) =
        2 * (K : ℤ) + max 0 ((K : ℤ) + a + b - 2 * m) := by
      calc
        _ = ∑ k ∈ Icc 1 K, (⌈((k + (a + b - (m : ℤ)) : ℤ) : ℝ) / m⌉ + 1) := by
          refine sum_congr rfl fun k _ => ?_
          rw [← ceil_add_modulus hm, show (k : ℤ) + a + b = k + (a + b - m) + m by omega]
        _ = _ := by
          rw [sum_add_distrib, sum_ceil_Icc_shift hm hK _ (by omega) (by omega)]
          simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
          rw [show (K : ℤ) + (a + b - m) - m = K + a + b - 2 * m by omega]
          ring
    rw [hsum, ite_eq_right hab]
    ring

-- Take residues of both coordinates and of the tail length using the same period.
private theorem tverbergTailSum_ceil_two_eq_mod (a b : ℤ) (m K : ℕ) :
    (∑ k ∈ Icc 1 K, tverbergSum Int.ceil ![a, b] m k) =
      ∑ k ∈ Icc 1 (K % m), tverbergSum Int.ceil ![a % m, b % m] m k := by
  have ha : Function.update ![a % (m : ℤ), b] (0 : Fin 2)
      (a % (m : ℤ) + a / (m : ℤ) * m) = ![a, b] := by
    ext i
    fin_cases i
    · simpa [add_comm (a % (m : ℤ))] using Int.ediv_mul_add_emod a (m : ℤ)
    · simp
  have hb : Function.update ![a % (m : ℤ), b % (m : ℤ)] (1 : Fin 2)
      (b % (m : ℤ) + b / (m : ℤ) * m) = ![a % (m : ℤ), b] := by
    ext i
    fin_cases i
    · simp
    · simpa [add_comm (b % (m : ℤ))] using Int.ediv_mul_add_emod b (m : ℤ)
  have hpa := ((tverbergPartialSum_vanish_and_periodic le_rfl ![a % (m : ℤ), b] m).2
    Int.ceil (by simp)).2
  have hpb := ((tverbergPartialSum_vanish_and_periodic le_rfl ![a % (m : ℤ), b % (m : ℤ)] m).2
    Int.ceil (by simp)).2
  have h₁ := (hpa K 0).2 K 0 (a / (m : ℤ))
  have h₂ := (hpb K 0).2 K 1 (b / (m : ℤ))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb] at h₁ h₂
  have h₃ := (hpb (K % m) (K / m)).1
  rw [show K % m + K / m * m = K by
    simpa only [add_comm, mul_comm] using Nat.div_add_mod K m] at h₃
  exact h₁.trans (h₂.trans h₃)

/-- **Sharp bounds for two-term tail sums of Tverberg's ceiling sum.** For integers $a, b$ and
natural numbers $m, K$, let
$T(a, b, m, K) = \sum_{k=1}^{K} f^{(\lceil \cdot \rceil)}((a, b), m, k)$, where
$f^{(\lceil \cdot \rceil)}$ is Tverberg's sum with $F$ the ceiling function. Then
$0 \le T(a, b, m, K) \le \lfloor m/2 \rfloor$ for all such $a, b, m, K$. Moreover, for every
natural number $r$, $T(r, r, 2r, 2r) = 0$ and $T(r, r, 2r, r) = r$.

The paper assumes $m, K \ge 1$; for $m = 0$ or $K = 0$ the sum is $0$, so these hypotheses are
not needed.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 7. -/
public theorem tverbergTailSum_ceil_two_bounds :
    (∀ (a b : ℤ) (m K : ℕ), 0 ≤ ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m k ∧
      ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m k ≤ ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ, ∑ k ∈ Finset.Icc 1 (2 * r), tverbergSum Int.ceil ![(r : ℤ), r] (2 * r) k = 0 ∧
        ∑ k ∈ Finset.Icc 1 r, tverbergSum Int.ceil ![(r : ℤ), r] (2 * r) k = r := by
  constructor
  · intro a b m K
    rcases eq_or_ne m 0 with rfl | hm
    · simp [tverbergSum_two]
    have hmZ : 0 < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hK := (Nat.mod_lt K (Nat.pos_of_ne_zero hm)).le
    rw [tverbergTailSum_ceil_two_eq_mod]
    rw [tverbergTailSum_ceil_two_eq_ramps (a := a % m) (b := b % m) (K := K % m)
      (Nat.pos_of_ne_zero hm) hK
      (Int.emod_nonneg _ hmZ.ne') (Int.emod_lt_of_pos _ hmZ)
      (Int.emod_nonneg _ hmZ.ne') (Int.emod_lt_of_pos _ hmZ)]
    have ha := Int.emod_nonneg a hmZ.ne'
    have ha' := Int.emod_lt_of_pos a hmZ
    have hb := Int.emod_nonneg b hmZ.ne'
    have hb' := Int.emod_lt_of_pos b hmZ
    simp only [max_def]
    split_ifs <;> omega
  · intro r
    constructor
    · exact (tverbergPartialSum_vanish_and_periodic le_rfl ![(r : ℤ), r] (2 * r)).2
        Int.ceil (by simp) |>.1
    · rcases eq_or_ne r 0 with rfl | hr
      · simp
      rw [tverbergTailSum_ceil_two_eq_ramps (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      push_cast
      simp only [ite_eq_right (show ¬ (r : ℤ) + r < 2 * r by omega),
        max_eq_left (show (r : ℤ) + r + r - 2 * (2 * r) ≤ 0 by omega),
        max_eq_left (show (r : ℤ) + r - 2 * r ≤ 0 by omega)]
      omega

-- A zero whole-period sum bounds a prefix by both its length and its complement's length.
private theorem abs_sum_Icc_le_half {f : ℕ → ℤ} {B : ℤ} {m t : ℕ} (ht : t ≤ m)
    (hB : 0 ≤ B) (hf : ∀ k, |f k| ≤ B) (hz : ∑ k ∈ Icc 1 m, f k = 0) :
    |∑ k ∈ Icc 1 t, f k| ≤ B * (m / 2 : ℕ) := by
  have bound (s : Finset ℕ) : |∑ k ∈ s, f k| ≤ B * s.card := calc
    _ ≤ ∑ k ∈ s, |f k| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ s, B := sum_le_sum fun i _ => hf i
    _ = _ := by simp [mul_comm]
  have hsub : Icc 1 t ⊆ Icc 1 m := Icc_subset_Icc_right ht
  have hcard : (Icc 1 m \ Icc 1 t).card = m - t := by
    rw [card_sdiff_of_subset hsub]; simp
  by_cases h : t ≤ m / 2
  · exact (by simpa using bound (Icc 1 t) : |∑ k ∈ Icc 1 t, f k| ≤ B * t).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hB)
  · have hs := sum_sdiff hsub (f := f)
    rw [hz] at hs
    have he : ∑ k ∈ Icc 1 t, f k = -(∑ k ∈ Icc 1 m \ Icc 1 t, f k) := by omega
    rw [he, abs_neg]
    exact (bound _).trans (mul_le_mul_of_nonneg_left (by rw [hcard]; exact_mod_cast
      (show m - t ≤ m / 2 by omega)) hB)

-- On the first half-period the ceiling of each shifted summand is constant.
private theorem ceil_half_period {r k : ℕ} (hk : 0 < k) (hkr : k ≤ r) (j : ℕ) :
    ⌈((k + (j : ℤ) * r : ℤ) : ℝ) / ↑(2 * r : ℕ)⌉ = ((j / 2 : ℕ) : ℤ) + 1 := by
  have hr : (0 : ℝ) < (2 * r : ℕ) := by exact_mod_cast (show 0 < 2 * r by omega)
  rw [Int.ceil_eq_iff, lt_div_iff₀ hr, div_le_iff₀ hr]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j <;>
    simp [Nat.mul_add_div] <;> constructor <;> nlinarith

/-- **Bounds for tail sums of Tverberg's ceiling sum.** Let $\ell \ge 2$. For a tuple
$a = (a_1, \dots, a_\ell)$ of integers and natural numbers $m, K$, let
$T(a, m, K) = \sum_{k=1}^{K} f^{(\lceil \cdot \rceil)}(a, m, k)$, where $f^{(\lceil \cdot \rceil)}$
is Tverberg's sum with $F$ the ceiling function. Then
$-2^{\ell-2} \lfloor m/2 \rfloor \le T(a, m, K) \le 2^{\ell-2} \lfloor m/2 \rfloor$ for all such
$a, m, K$. Moreover, for every natural number $r$, if $a_i = r$ for every $i$, then
$T(a, 2r, r) = (-1)^\ell \, 2^{\ell-2} \, r$.

Theorem 8 as recorded asserts this equality for every $K$, which is false: for $\ell = 3$, $m = 2$,
$a_i = 1$ and $K = 2$ the sum is $0$, not $-2$. The paper's proof establishes it at $K = m/2$,
which is what is stated here.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 8. -/
public theorem tverbergTailSum_ceil_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m K : ℕ),
      -(2 ^ (ℓ - 2) * ((m / 2 : ℕ) : ℤ)) ≤ ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil a m k ∧
        ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil a m k ≤ 2 ^ (ℓ - 2) * ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ, ∑ k ∈ Finset.Icc 1 r, tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) k =
        (-1) ^ ℓ * 2 ^ (ℓ - 2) * r := by
  constructor
  · intro a m K
    rcases eq_or_ne m 0 with rfl | hm
    · simp [tverbergSum]
    let t := K % m
    obtain ⟨hz, hperiod⟩ := (tverbergPartialSum_vanish_and_periodic hℓ a m).2 Int.ceil (by simp)
    have hreduce := (hperiod t (K / m)).1
    rw [show t + K / m * m = K by simpa [t, mul_comm] using Nat.mod_add_div K m] at hreduce
    rw [hreduce]
    have h := abs_sum_Icc_le_half (Nat.mod_lt K (Nat.pos_of_ne_zero hm)).le
      (show (0 : ℤ) ≤ 2 ^ (ℓ - 2) by positivity)
      (fun k : ℕ => abs_le.mpr ((tverbergSum_ceil_bounds hℓ).1 a m k)) hz
    exact abs_le.mp h
  · intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have hterm (k : ℕ) (hk : k ∈ Icc 1 r) :
        tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) k =
          tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r := by
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk
      rw [tverbergSum_const_eq_sum, tverbergSum_const_eq_sum]
      exact sum_congr rfl fun j _ => by rw [ceil_half_period h₁ h₂ j,
        ceil_half_period (Nat.pos_of_ne_zero hr) le_rfl j]
    rw [sum_congr rfl hterm, (tverbergSum_ceil_bounds hℓ).2 r (Nat.pos_of_ne_zero hr) |>.2]
    simp [mul_comm]

end MetaMathlibExt
