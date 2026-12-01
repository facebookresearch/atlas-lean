/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Sharp bounds for Tverberg's floor and ceiling sums

For tuples of length at least two, a shift of the integer numerator reduces the ceiling sum
at a positive modulus to the round-half-up sum. The zero modulus gives zero. When every
coordinate is `r > 0`, the modulus is `2 * r`, and the shift is `0` or `r`, every argument is a
half-integer, so no shift is needed to transfer the equality cases.

An integer-grid shift transfers the ceiling bounds to the floor sum under the same length
condition, including modulus zero. For the constant tuples above, the corresponding
half-integer shift interchanges the two extremizers, using periodicity in the shift.

## References

* Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
  *Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
  Functions*, INTEGERS 25 (2025), Article A45, pp. 1–37, Theorem 4 (pp. 24–25).
  https://math.colgate.edu/~integers/z45/z45.pdf
* The proof uses `tverbergSum_round_bounds` (Theorem 5, pp. 26–27) from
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
          tverbergSum Int.floor (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r =
            (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2) := by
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

end MetaMathlibExt
