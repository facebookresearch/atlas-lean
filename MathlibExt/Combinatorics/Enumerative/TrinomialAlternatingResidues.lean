/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating trinomial sums modulo three and five

Instead of the roots-of-unity filter in Otmani's Corollary 10, we work in the integer
algebra of the additive group `ZMod m`. Evaluating the trinomial polynomial at the
negative of the generator signs each coefficient. Centering at the row index makes
one row step convolution with weights `1, -1, 1` at offsets `-1, 0, 1`.
Reflection identifies opposite residues, leaving a two-term or three-term system;
the powers of two and the Lucas numbers solve those systems, respectively.
-/

open AddMonoidAlgebra Polynomial
open scoped BigOperators

namespace MetaMathlibExt

private noncomputable def trinomialPoly : Polynomial ℕ := 1 + X + X ^ 2

private lemma trinomialPoly_degree (n : ℕ) : (trinomialPoly ^ n).natDegree ≤ 2 * n := by
  rw [mul_comm]
  apply natDegree_pow_le_of_le
  apply natDegree_add_le_of_degree_le
  · simp
  · simp

/-- The centered step kernel for the signed rows. -/
private noncomputable def cyclicKernel (m : ℕ) : AddMonoidAlgebra ℤ (ZMod m) :=
  single (-1) 1 - single 0 1 + single 1 1

private noncomputable def signedEval (m : ℕ) :
    Polynomial ℕ →+* AddMonoidAlgebra ℤ (ZMod m) :=
  eval₂RingHom ((singleZeroRingHom (R := ℤ) (M := ZMod m)).comp (Nat.castRingHom ℤ))
    (single 1 (-1))

/-- The signed coefficient sum at offset `r` from the center of row `n`. -/
private noncomputable def cyclicSum (m n : ℕ) (r : ZMod m) : ℤ :=
  (cyclicKernel m ^ n).coeff r

private lemma cyclicSum_zero (m : ℕ) (r : ZMod m) :
    cyclicSum m 0 r = if (0 : ZMod m) = r then 1 else 0 := by
  rw [cyclicSum, pow_zero, AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_apply]

private lemma cyclicSum_succ (m n : ℕ) (r : ZMod m) :
    cyclicSum m (n + 1) r = cyclicSum m n (r + 1) - cyclicSum m n r +
      cyclicSum m n (r - 1) := by
  simp [cyclicSum, pow_succ', cyclicKernel, add_mul, sub_eq_add_neg, add_comm]

private lemma cyclicSum_neg (m n : ℕ) (r : ZMod m) :
    cyclicSum m n (-r) = cyclicSum m n r := by
  induction n generalizing r with
  | zero => simp [cyclicSum_zero, eq_comm]
  | succ n ih =>
    rw [cyclicSum_succ, cyclicSum_succ,
      show -r + 1 = -(r - 1) by simp [sub_eq_add_neg, neg_add_rev, add_comm],
      show -r - 1 = -(r + 1) by simp [sub_eq_add_neg, neg_add_rev, add_comm], ih, ih, ih]
    ring

private lemma kernel_pow_eq_eval (m n : ℕ) :
    cyclicKernel m ^ n = single (-(n : ZMod m)) 1 * signedEval m (trinomialPoly ^ n) := by
  have hkernel : cyclicKernel m = single (-1 : ZMod m) 1 * signedEval m trinomialPoly := by
    simp [signedEval, trinomialPoly, cyclicKernel, eval₂_X, mul_add,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      sub_eq_add_neg, add_assoc, show (-1 : ZMod m) + 2 = 1 by ring]
  rw [hkernel, mul_pow, AddMonoidAlgebra.single_pow, map_pow, one_pow]
  simp

private lemma cyclicSum_eq_range (m n x : ℕ) :
    cyclicSum m n ((x : ZMod m) - n) =
      ∑ j ∈ Finset.range (2 * n + 1), if (j : ZMod m) = x then
        (trinomialCoefficient n j : ℤ) * (-1) ^ j else 0 := by
  rw [cyclicSum, kernel_pow_eq_eval]
  simp only [coeff_single_mul_apply, neg_neg, one_mul, signedEval, coe_eval₂RingHom]
  rw [show (n : ZMod m) + ((x : ZMod m) - n) = x by ring,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (trinomialPoly_degree n))]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (single 0 (trinomialCoefficient n j : ℤ) *
      (single (1 : ZMod m) (-1)) ^ j).coeff (x : ZMod m) = _
  simp only [AddMonoidAlgebra.single_pow, nsmul_one, AddMonoidAlgebra.single_mul_single,
    zero_add, coeff_single, Finsupp.single_apply]

private lemma trinomialCoefficient_zero_of_bound (n j : ℕ) (h : 2 * n < j) :
    trinomialCoefficient n j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((trinomialPoly_degree n).trans_lt h)

/-- Reindex the retained columns by the Euclidean quotient, ignoring only zero terms
beyond the degree of the row. -/
private lemma cyclicSum_eq_progression (m n x : ℕ) (hm : Odd m) (hx : x < m) :
    cyclicSum m n ((x : ZMod m) - n) =
      ∑ k ∈ Finset.range (2 * n + 1),
        (trinomialCoefficient n (m * k + x) : ℤ) * (-1) ^ (k + x) := by
  have hmod (j : ℕ) : (j : ZMod m) = x ↔ j % m = x := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx]
  have hsign (k : ℕ) : (-1 : ℤ) ^ (m * k + x) = (-1) ^ (k + x) := by
    rw [pow_add, pow_mul, hm.neg_one_pow, pow_add]
  have hsplit (j : ℕ) (h : (j : ZMod m) = x) : m * (j / m) + x = j := by
    simpa only [add_comm, (hmod j).mp h] using Nat.mod_add_div j m
  rw [cyclicSum_eq_range]
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ j / m) ?_ ?_ ?_ ?_
  · intro j hj _
    exact Finset.mem_range.mpr ((Nat.div_le_self j m).trans_lt (Finset.mem_range.mp hj))
  · intro j₁ _ h₁ j₂ _ h₂ h
    have e₁ : (j₁ : ZMod m) = x := by by_contra! h'; simp [h'] at h₁
    have e₂ : (j₂ : ZMod m) = x := by by_contra! h'; simp [h'] at h₂
    rw [← hsplit j₁ e₁, ← hsplit j₂ e₂, h]
  · intro k _ hk
    have hmk : m * k + x ≤ 2 * n := by
      by_contra! h
      simp [trinomialCoefficient_zero_of_bound n _ h] at hk
    have hz : ((m * k + x : ℕ) : ZMod m) = x := by
      simp [Nat.cast_add, Nat.cast_mul]
    refine ⟨m * k + x, Finset.mem_range.mpr (Nat.lt_succ_of_le hmk), ?_, ?_⟩
    · simpa only [hz, ite_true, hsign] using hk
    · rw [add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt hx, zero_add]
  · intro j _ hj
    have e : (j : ZMod m) = x := by by_contra! h; simp [h] at hj
    rw [ite_eq_left e, ← hsign, hsplit j e]

private lemma cyclicSum_three_step (n : ℕ) :
    cyclicSum 3 (n + 1) 0 = -cyclicSum 3 n 0 + 2 * cyclicSum 3 n 1 ∧
    cyclicSum 3 (n + 1) 1 = cyclicSum 3 n 0 := by
  constructor
  · rw [cyclicSum_succ, zero_add, zero_sub, cyclicSum_neg]
    ring
  · rw [cyclicSum_succ, show (1 + 1 : ZMod 3) = -1 by decide, sub_self, cyclicSum_neg]
    ring

private lemma cyclicSum_five_step (n : ℕ) :
    cyclicSum 5 (n + 1) 0 = -cyclicSum 5 n 0 + 2 * cyclicSum 5 n 1 ∧
    cyclicSum 5 (n + 1) 1 = cyclicSum 5 n 0 - cyclicSum 5 n 1 + cyclicSum 5 n 2 ∧
    cyclicSum 5 (n + 1) 2 = cyclicSum 5 n 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cyclicSum_succ, zero_add, zero_sub, cyclicSum_neg]
    ring
  · rw [cyclicSum_succ, show (1 + 1 : ZMod 5) = 2 by decide, sub_self]
    ring
  · rw [cyclicSum_succ, show (2 + 1 : ZMod 5) = -2 by decide,
      show (2 - 1 : ZMod 5) = 1 by decide, cyclicSum_neg]
    ring

private lemma cyclicSum_three_closed (n : ℕ) :
    3 * cyclicSum 3 n 0 = (-1) ^ n * 2 ^ (n + 1) + 1 ∧
    3 * cyclicSum 3 n 1 = (-1) ^ (n + 1) * 2 ^ n + 1 := by
  induction n with
  | zero => norm_num [cyclicSum_zero]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := cyclicSum_three_step n
    refine ⟨?_, ?_⟩
    · rw [h0]
      simp only [pow_succ] at *
      linear_combination -ih.1 + 2 * ih.2
    · rw [h1]
      simp only [pow_succ] at *
      linear_combination ih.1

-- Index the positive rows by `n + 1`, so the last Lucas index is `2*n + 1`.
private lemma cyclicSum_five_closed_succ (n : ℕ) :
    5 * cyclicSum 5 (n + 1) 0 = 2 * (-1) ^ (n + 1) * lucasNumber (2 * n + 2) + 1 ∧
    5 * cyclicSum 5 (n + 1) 1 = (-1) ^ (n + 2) * lucasNumber (2 * n + 3) + 1 ∧
    5 * cyclicSum 5 (n + 1) 2 = (-1) ^ (n + 1) * lucasNumber (2 * n + 1) + 1 := by
  induction n with
  | zero =>
    obtain ⟨h0, h1, h2⟩ := cyclicSum_five_step 0
    norm_num [h0, h1, h2, cyclicSum_zero, lucasNumber,
      show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := cyclicSum_five_step (n + 1)
    have L (j : ℕ) : (lucasNumber (j + 2) : ℤ) =
        lucasNumber (j + 1) + lucasNumber j := by rw [lucasNumber, Nat.cast_add]
    have l₃ := L (2 * n + 1)
    have l₄ := L (2 * n + 2)
    have l₅ := L (2 * n + 3)
    simp only [show ∀ j : ℕ, 2 * (n + 1) + j = 2 * n + (2 + j) by intro j; omega,
      Nat.reduceAdd] at *
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, l₄]
      simp only [pow_succ] at *
      linear_combination -ih.1 + 2 * ih.2.1
    · rw [h1, l₅, l₄]
      simp only [pow_succ] at *
      linear_combination ih.1 - ih.2.1 + ih.2.2 +
        (-1 : ℤ) ^ n * l₃
    · rw [h2]
      exact ih.2.1

private lemma cyclicSum_five_closed (n : ℕ) :
    5 * cyclicSum 5 n 0 = 2 * (-1) ^ n * lucasNumber (2 * n) + 1 ∧
    5 * cyclicSum 5 n 1 = (-1) ^ (n + 1) * lucasNumber (2 * n + 1) + 1 ∧
    (1 ≤ n → 5 * cyclicSum 5 n 2 = (-1) ^ n * lucasNumber (2 * n - 1) + 1) := by
  cases n with
  | zero => norm_num [cyclicSum_zero, lucasNumber, show (0 : ZMod 5) ≠ 1 by decide]
  | succ n =>
    obtain ⟨h0, h1, h2⟩ := cyclicSum_five_closed_succ n
    refine ⟨?_, ?_, fun _ ↦ ?_⟩
    · simpa only [show 2 * (n + 1) = 2 * n + 2 by omega] using h0
    · simpa only [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] using h1
    · simpa only [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] using h2

private lemma sub_eq_zero_of_modEq {m a b : ℕ} (h : a ≡ b [MOD m]) :
    (a : ZMod m) - b = 0 :=
  sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff a b m).mpr h)

private lemma sub_eq_neg_or_pos {m n x d : ℕ}
    (h : n ≡ x + d [MOD m] ∨ x ≡ n + d [MOD m]) :
    (x : ZMod m) - n = -(d : ZMod m) ∨ (x : ZMod m) - n = d := by
  rcases h with h | h
  · left
    have hn := (ZMod.natCast_eq_natCast_iff n (x + d) m).mpr h
    rw [Nat.cast_add] at hn
    rw [hn]
    ring
  · right
    have hx := (ZMod.natCast_eq_natCast_iff x (n + d) m).mpr h
    rw [Nat.cast_add] at hx
    rw [hx]
    ring

/-- **Alternating trinomial sums over residue classes modulo 3 and 5.** Write
$\binom{n}{k}_2$ for the trinomial coefficient, the coefficient of $x^k$ in $(1+x+x^2)^n$, and
$L_m$ for the Lucas numbers ($L_0 = 2$, $L_1 = 1$, $L_{m+2} = L_{m+1} + L_m$). Let $n$ and $x$ be
natural numbers.

If $x < 3$, then $3 \sum_{k=0}^{2n} (-1)^{k+x} \binom{n}{3k+x}_2$ equals $(-1)^n 2^{n+1} + 1$
when $n \equiv x \pmod 3$, and $(-1)^{n+1} 2^n + 1$ otherwise.

If $x < 5$, let $S = 5 \sum_{k=0}^{2n} (-1)^{k+x} \binom{n}{5k+x}_2$. Then
$S = 2 (-1)^n L_{2n} + 1$ when $n \equiv x \pmod 5$, $S = (-1)^{n+1} L_{2n+1} + 1$ when
$n \equiv x \pm 1 \pmod 5$, and $S = (-1)^n L_{2n-1} + 1$ when $n \ge 1$ and
$n \equiv x \pm 2 \pmod 5$.

The paper does not bound $x$; the last case excludes $n = 0$, where it would need $L_{-1}$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Corollary 10 (`jis-2025-25.3.5-cor-10`). -/
public theorem trinomialCoefficient_alternating_sums_mod_three_five (n x : ℕ) :
    (x < 3 →
      3 * ∑ k ∈ Finset.range (2 * n + 1),
          (trinomialCoefficient n (3 * k + x) : ℤ) * (-1) ^ (k + x) =
        if n ≡ x [MOD 3] then (-1) ^ n * 2 ^ (n + 1) + 1 else (-1) ^ (n + 1) * 2 ^ n + 1) ∧
    (x < 5 →
      let S := 5 * ∑ k ∈ Finset.range (2 * n + 1),
          (trinomialCoefficient n (5 * k + x) : ℤ) * (-1) ^ (k + x)
      (n ≡ x [MOD 5] → S = 2 * (-1) ^ n * lucasNumber (2 * n) + 1) ∧
        (n ≡ x + 1 [MOD 5] ∨ x ≡ n + 1 [MOD 5] → S = (-1) ^ (n + 1) * lucasNumber (2 * n + 1) + 1) ∧
        (1 ≤ n → n ≡ x + 2 [MOD 5] ∨ x ≡ n + 2 [MOD 5] →
          S = (-1) ^ n * lucasNumber (2 * n - 1) + 1)) := by
  constructor
  · intro hx
    rw [← cyclicSum_eq_progression 3 n x (by decide) hx]
    by_cases h : n ≡ x [MOD 3]
    · rw [ite_eq_left h, sub_eq_zero_of_modEq h.symm]
      exact (cyclicSum_three_closed n).1
    · rw [ite_eq_right h]
      have hne : (x : ZMod 3) - n ≠ 0 := by
        intro hz
        exact h ((ZMod.natCast_eq_natCast_iff n x 3).mp (sub_eq_zero.mp hz).symm)
      have hres (r : ZMod 3) : r = 0 ∨ r = 1 ∨ r = -1 := by
        fin_cases r
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by decide : (2 : ZMod 3) = -1))
      rcases (hres _).resolve_left hne with hr | hr
      · rw [hr]
        exact (cyclicSum_three_closed n).2
      · rw [hr, cyclicSum_neg]
        exact (cyclicSum_three_closed n).2
  · intro hx
    dsimp only
    rw [← cyclicSum_eq_progression 5 n x (by decide) hx]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [sub_eq_zero_of_modEq h.symm]
      exact (cyclicSum_five_closed n).1
    · intro h
      rcases sub_eq_neg_or_pos h with hr | hr
      · rw [hr, cyclicSum_neg]
        exact (cyclicSum_five_closed n).2.1
      · rw [hr]
        exact (cyclicSum_five_closed n).2.1
    · intro hn h
      rcases sub_eq_neg_or_pos h with hr | hr
      · rw [hr, cyclicSum_neg]
        exact (cyclicSum_five_closed n).2.2 hn
      · rw [hr]
        exact (cyclicSum_five_closed n).2.2 hn

end MetaMathlibExt
