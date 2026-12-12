/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.GaussSum
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.LargeSieveFarey
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic

/-!
# The multiplicative large sieve for primitive characters

The large sieve inequality for primitive Dirichlet characters, deduced from the additive large
sieve over Farey fractions through Gauss sums.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 27,
Theorem 4.
-/

@[expose] public section

open scoped ComplexConjugate

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

/-- For a primitive Dirichlet character `χ` modulo `q` and every `n` modulo `q`,
$$\chi(n)\,\tau(\bar\chi) = \sum_{b \bmod q} \bar\chi(b)\, e(nb/q),$$
where `τ(χ⁻¹)` is the Gauss sum of `χ⁻¹` against the standard additive character
`e(x / q) = exp(2πix/q)`. For `n` coprime to `q` this holds for every character; for the other
`n` both sides vanish because `χ` is primitive.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 9. -/
private theorem primitive_char_mul_gaussSum_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n * gaussSum χ⁻¹ ZMod.stdAddChar = ∑ b, χ⁻¹ b * ZMod.stdAddChar (n * b) := by
  have h := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ.inv n
  rw [inv_inv] at h
  rw [← h, gaussSum]
  simp only [AddChar.mulShift_apply]

/-- For a primitive Dirichlet character `χ` modulo `q`, a finite set `S` of natural numbers and
complex numbers `a n`,
$$\tau(\bar\chi) \sum_{n \in S} a_n \chi(n) = \sum_{b \bmod q} \bar\chi(b)\, S(b/q),
\qquad S(b/q) = \sum_{n \in S} a_n e(nb/q).$$

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 27. -/
theorem primitive_charSum_mul_gaussSum_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (S : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ S, a n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ b, χ⁻¹ b * ∑ n ∈ S, a n * ZMod.stdAddChar ((n : ZMod q) * b) := by
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, primitive_char_mul_gaussSum_inv hχ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => ?_
  ring

open Classical in
/-- **Orthogonality of Dirichlet characters in mean square.** For `q ≥ 1` and any function
`F` on `ℤ / qℤ`,
$$\sum_{\chi \bmod q} \Bigl|\sum_{b \bmod q} \bar\chi(b) F(b)\Bigr|^2
= \varphi(q) \sum_{b \in (\mathbb{Z}/q\mathbb{Z})^\times} |F(b)|^2.$$

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 27. -/
theorem sum_norm_sq_twisted_eq (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ b, χ⁻¹ b * F b‖ ^ 2 =
      (q.totient : ℝ) * ∑ b with IsUnit b, ‖F b‖ ^ 2 := by
  have hz : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : ∀ (χ : DirichletCharacter ℂ q) (c : ZMod q), conj (χ⁻¹ c) = χ c := by
    intro χ c
    rw [← Complex.star_def, MulChar.star_apply', inv_inv]
  have horth : ∀ b c : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ c =
      if IsUnit b ∧ c = b then (q.totient : ℂ) else 0 := by
    intro b c
    simp_rw [MulChar.inv_apply, ← map_mul]
    rw [DirichletCharacter.sum_characters_eq]
    by_cases hb : IsUnit b
    · rw [if_congr (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hb) rfl rfl, mul_one]
      simp only [hb, true_and]
    · rw [Ring.inverse_non_unit b hb, zero_mul]
      have h01 : ¬ ((0 : ZMod q) = 1) := by
        intro h
        have := subsingleton_of_zero_eq_one h
        exact hb (isUnit_of_subsingleton b)
      simp only [h01, hb, false_and, ite_false]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hz]
  calc ∑ χ : DirichletCharacter ℂ q, (∑ b, χ⁻¹ b * F b) * conj (∑ b, χ⁻¹ b * F b)
      = ∑ c, ∑ b, F b * conj (F c) * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ c := by
        simp only [map_sum, map_mul, hconj, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun χ _ => ?_
        ring
    _ = ∑ b, ∑ c, F b * conj (F c) * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ c :=
        Finset.sum_comm
    _ = ∑ b, if IsUnit b then F b * conj (F b) * (q.totient : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [horth]
        by_cases hb : IsUnit b
        · simp [hb]
        · simp [hb]
    _ = (q.totient : ℂ) * ∑ b with IsUnit b, F b * conj (F b) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring

/-- The standard additive character of `ℤ / qℤ` at `n k` is `exp(2πi n k / q)`. -/
private theorem stdAddChar_natCast_mul (q : ℕ) [NeZero q] (n k : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (k : ZMod q)) =
      Complex.exp (((2 * Real.pi * (n * ((k : ℝ) / q)) : ℝ) : ℂ) * Complex.I) := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  congr 1
  push_cast
  field_simp

open Classical in
/-- **Primitive characters against Farey fractions with denominator `q`.** For `q ≥ 1`, a
finite set `S` of natural numbers and complex numbers `a n`,
$$q \sideset{}{^*}\sum_{\chi \bmod q} \Bigl|\sum_{n \in S} a_n \chi(n)\Bigr|^2
\le \varphi(q) \sum_{\substack{0 \le b < q \\ (b, q) = 1}}
\Bigl|\sum_{n \in S} a_n e(nb/q)\Bigr|^2,$$
where `∑*` runs over the primitive Dirichlet characters modulo `q` and `e(x) = exp(2πix)`.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 27. -/
theorem primitive_charSum_sq_le (q : ℕ) [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ‖∑ n ∈ S, a n * χ n‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ S, a n *
          Complex.exp (((2 * Real.pi * (n * ((b : ℝ) / q)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  let F : ZMod q → ℂ := fun b => ∑ n ∈ S, a n * ZMod.stdAddChar ((n : ZMod q) * b)
  have hprim : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ S, a n * χ n‖ ^ 2 = ‖∑ b, χ⁻¹ b * F b‖ ^ 2 := by
    intro χ hχ
    rw [← primitive_charSum_mul_gaussSum_inv hχ S a, norm_mul, mul_pow,
      DirichletCharacter.norm_gaussSum_stdAddChar (χ := χ⁻¹) hχ.inv,
      Real.sq_sqrt (Nat.cast_nonneg q)]
    ring
  have hunits : ∑ b with IsUnit b, ‖F b‖ ^ 2 =
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ S, a n *
          Complex.exp (((2 * Real.pi * (n * ((b : ℝ) / q)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    symm
    apply Finset.sum_nbij' (fun k : ℕ => (k : ZMod q)) ZMod.val
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hk ⊢
      exact (ZMod.isUnit_iff_coprime k q).mpr hk.2
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨ZMod.val_lt b, (ZMod.isUnit_iff_coprime b.val q).mp ?_⟩
      rwa [ZMod.natCast_zmod_val]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ZMod.val_cast_of_lt hk.1
    · intro b _
      exact ZMod.natCast_zmod_val b
    · intro k _
      simp only [F, stdAddChar_natCast_mul]
  calc (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ‖∑ n ∈ S, a n * χ n‖ ^ 2
      = ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ‖∑ b, χ⁻¹ b * F b‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ hχ => ?_
        exact hprim χ (Finset.mem_filter.mp hχ).2
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ b, χ⁻¹ b * F b‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
    _ = _ := by rw [sum_norm_sq_twisted_eq, hunits]

open Classical in
/-- **Multiplicative large sieve.** For natural numbers $Q$, $M$, $N$ and complex numbers
$a_n$,
$$\sum_{q \le Q} \frac{q}{\varphi(q)} \sideset{}{^*}\sum_{\chi \bmod q}
\Bigl|\sum_{M < n \le M + N} a_n \chi(n)\Bigr|^2 \le (N + 2Q^2) \sum_{M < n \le M + N} |a_n|^2,$$
where $\sum^*$ runs over the primitive Dirichlet characters modulo $q$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 27, Theorem 4 (with the
constant $N + Q^2$). -/
theorem primitive_largeSieve (Q M N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      ((N : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  have hsum : 0 ≤ ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by positivity
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ Finset.Ioc M (M + N), a n *
          Complex.exp (((2 * Real.pi * (n * ((b : ℝ) / q)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have : NeZero q := ⟨by omega⟩
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        have h := primitive_charSum_sq_le q (Finset.Ioc M (M + N)) a
        rw [div_mul_eq_mul_div, div_le_iff₀ hφ]
        linarith
    _ ≤ ((N : ℝ) + 3 * (Q : ℝ) ^ 2 / 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
        fareyLargeSieve_Ioc Q M N a
    _ ≤ _ := by
        gcongr
        have := sq_nonneg (Q : ℝ)
        linarith

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
