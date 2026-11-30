/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Epstein
public import MathlibExt.NumberTheory.QuadraticForms.RootLattice
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Lattice sums of a positive definite binary form, by the second coordinate

For `q(x, y) = a x² + b x y + c y²` with integer coefficients, `a > 0` and `b² - 4ac < 0`, and
`Re s > 1`:
1. `½ ∑_{(m,n) ≠ 0} q(m,n)^{-s} = a^{-s} ζ(2s) + ∑_{m ∈ ℤ, n ≥ 1} q(m,n)^{-s}`;
2. `∑_{(m,n) ≠ 0} q(m,n)^{-s} = ζ(2s) ∑_{gcd(m,n) = 1} q(m,n)^{-s}`;
3. `½ ∑_{gcd(m,n) = 1} q(m,n)^{-s} = a^{-s} + ∑_{m ∈ ℤ, n ≥ 1, gcd(m,n) = 1} q(m,n)^{-s}`,
all series converging absolutely. These are the lattice sums behind Oesterlé's (1.3.1) and (1.3.2).

## Proof

With `τ` the root of `a τ² + b τ + c = 0` in the upper half-plane, `q(m, n) = a |n τ - m|²`, so
`q(m, n)^{-s} = (a Im τ)^{-s} · oggTerm τ s (n, -m)` for main's
`MetaMathlibExt.oggTerm z s p = (|p₁ z + p₂|² / Im z)^{-s}`. Items 2 and 3 are main's level-one
identities `MetaMathlibExt.LSeries_one_mul_tsum_coprimePairs` and
`MetaMathlibExt.two_mul_eisensteinSeriesGamma0` with `MetaMathlibExt.eisensteinSeriesGamma0_eq`,
transported along this translation; summability is `MetaMathlibExt.summable_oggTerm`. Item 1
regroups the pairs `±(m, n)` and the pairs `(m, 0)`.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.1) and (1.3.2) (§1.3, p. 312).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex

namespace PositiveDefiniteFormLatticeSums

-- The value `q(p) = a p₁² + b p₁ p₂ + c p₂²`.
private def formValue (a b c : ℤ) (p : ℤ × ℤ) : ℤ := a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2

-- The root `τ = (-b + i √(4ac - b²)) / (2a)` in the upper half-plane.
private noncomputable def root (a b c : ℤ) : ℂ :=
  (-(b : ℂ) + I * (Real.sqrt (4 * a * c - b ^ 2) : ℂ)) / (2 * a)

private theorem root_im {a b c : ℤ} (ha : 0 < a) :
    (root a b c).im = Real.sqrt (4 * a * c - b ^ 2) / (2 * a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  simp [root, Complex.div_im, Complex.normSq]
  field_simp

private theorem root_im_pos {a b c : ℤ} (ha : 0 < a) (hD : b ^ 2 - 4 * a * c < 0) :
    0 < (root a b c).im := by
  rw [root_im ha]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h : (0 : ℝ) < 4 * a * c - b ^ 2 := by
    have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by exact_mod_cast hD
    push_cast at this; linarith
  positivity

private theorem root_isRoot {a b c : ℤ} (ha : 0 < a) (hD : b ^ 2 - 4 * a * c < 0) :
    (a : ℂ) * root a b c ^ 2 + b * root a b c + c = 0 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h : (0 : ℝ) ≤ 4 * a * c - b ^ 2 := by
    have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by exact_mod_cast hD
    push_cast at this; linarith
  have hr : ((Real.sqrt (4 * a * c - b ^ 2) : ℝ) : ℂ) ^ 2 = 4 * a * c - b ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt h]; push_cast; ring
  simp only [root]
  field_simp
  linear_combination I ^ 2 * hr + (4 * (a : ℂ) * c - b ^ 2) * I_sq

-- `a · |n τ - m|² = q(m, n)` for the root `τ`.
private theorem formValue_eq {a b c : ℤ} (ha : 0 < a) (hD : b ^ 2 - 4 * a * c < 0) (p : ℤ × ℤ) :
    ((formValue a b c p : ℤ) : ℝ) =
      a * Complex.normSq ((p.2 : ℂ) * root a b c + ((-p.1 : ℤ) : ℂ)) := by
  set τ := root a b c
  have hroot := root_isRoot ha hD
  have him : τ.im ≠ 0 := (root_im_pos ha hD).ne'
  have h1 := BinaryQuadraticForm.mul_root_mul_conj him hroot
  have h2 := BinaryQuadraticForm.mul_root_add_conj him hroot
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← Complex.mul_conj]
  simp only [formValue]
  push_cast
  simp only [map_add, map_mul, map_neg, map_intCast]
  linear_combination -(p.2 : ℂ) ^ 2 * h1 + (p.1 : ℂ) * p.2 * h2

-- `q(p)^{-s} = (a Im τ)^{-s} · oggTerm τ s (p₂, -p₁)`.
private theorem cpow_formValue {a b c : ℤ} (ha : 0 < a) (hD : b ^ 2 - 4 * a * c < 0) (s : ℂ)
    (p : ℤ × ℤ) :
    ((formValue a b c p : ℤ) : ℂ) ^ (-s) =
      (((a : ℝ) * (root a b c).im : ℝ) : ℂ) ^ (-s) * oggTerm (root a b c) s (p.2, -p.1) := by
  have him := root_im_pos ha hD
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [oggTerm, ← Complex.mul_cpow_ofReal_nonneg (by positivity)
    (div_nonneg (Complex.normSq_nonneg _) him.le)]
  congr 1
  rw [← Complex.ofReal_intCast, formValue_eq ha hD p, ← Complex.ofReal_mul]
  congr 1
  field_simp

end PositiveDefiniteFormLatticeSums

open PositiveDefiniteFormLatticeSums

/-- **Lattice sums of a positive definite binary form, by the second coordinate.** Let
`q(x, y) = a x² + b x y + c y²` with integer coefficients, `a > 0` and `b² - 4ac < 0`, and let
`Re s > 1`. Writing `F(m, n) = q(m, n)^{-s}` (so `F(0, 0) = 0`), the series `∑ F` over `ℤ × ℤ`
converges absolutely, and
$$\frac12 \sum_{(m,n) \ne (0,0)} q(m,n)^{-s}
  = a^{-s}\zeta(2s) + \sum_{m \in \mathbb{Z},\ n \ge 1} q(m,n)^{-s},$$
$$\sum_{(m,n) \ne (0,0)} q(m,n)^{-s} = \zeta(2s) \sum_{\gcd(m,n) = 1} q(m,n)^{-s},$$
$$\frac12 \sum_{\gcd(m,n) = 1} q(m,n)^{-s}
  = a^{-s} + \sum_{m \in \mathbb{Z},\ n \ge 1,\ \gcd(m,n) = 1} q(m,n)^{-s},$$
with `gcd(m, n) = 1` written `IsCoprime m n` and the restricted sums as sums of indicators over
`ℤ × ℤ`.

The second and third identities are main's level-one Epstein/Ogg identities
`MetaMathlibExt.LSeries_one_mul_tsum_coprimePairs` and
`MetaMathlibExt.two_mul_eisensteinSeriesGamma0` (with `MetaMathlibExt.eisensteinSeriesGamma0_eq`),
transported along `q(m, n) = a |n τ - m|²`, where
`τ` is the root of `a τ² + b τ + c = 0` in the upper half-plane, which turns `q(m, n)^{-s}` into
`(a Im τ)^{-s}` times `MetaMathlibExt.oggTerm τ s (n, -m)`; summability is
`MetaMathlibExt.summable_oggTerm`. The first identity regroups the pairs `±(m, n)` and `(m, 0)`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.1) and (1.3.2) (§1.3, p. 312), stated there for
the reduced forms of discriminant `-d` without proof. -/
theorem positiveDefiniteForm_latticeSums {a b c : ℤ} (ha : 0 < a) (hD : b ^ 2 - 4 * a * c < 0)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : ℤ × ℤ => ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) ∧
      (1 / 2 : ℂ) * ∑' p : ℤ × ℤ, ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s) =
        (a : ℂ) ^ (-s) * riemannZeta (2 * s) + ∑' p : ℤ × ℤ, {p : ℤ × ℤ | 0 < p.2}.indicator
          (fun p => ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) p ∧
      ∑' p : ℤ × ℤ, ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s) =
        riemannZeta (2 * s) * ∑' p : ℤ × ℤ, {p : ℤ × ℤ | IsCoprime p.1 p.2}.indicator
          (fun p => ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) p ∧
      (1 / 2 : ℂ) * ∑' p : ℤ × ℤ, {p : ℤ × ℤ | IsCoprime p.1 p.2}.indicator
          (fun p => ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) p =
        (a : ℂ) ^ (-s) + ∑' p : ℤ × ℤ, {p : ℤ × ℤ | 0 < p.2 ∧ IsCoprime p.1 p.2}.indicator
          (fun p => ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) p := by
  set F : ℤ × ℤ → ℂ := fun p => ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)
    with hF
  set τ := root a b c
  set κ : ℂ := (((a : ℝ) * τ.im : ℝ) : ℂ) ^ (-s)
  set G := oggTerm τ s
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.2, -p.1), fun p => (-p.2, p.1), fun p => by simp,
    fun p => by simp⟩
  have hτ : 0 < τ.im := root_im_pos ha hD
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hFe : ∀ p, F p = κ * G (e p) := fun p => cpow_formValue ha hD s p
  have hG : Summable G := summable_oggTerm hτ hs
  have hFs : Summable F := by
    rw [show F = fun p => κ * G (e p) from funext hFe]
    exact ((e.summable_iff (f := G)).2 hG).mul_left κ
  -- Transport of indicator sums along `e`.
  have transport : ∀ S T : Set (ℤ × ℤ), (∀ p, p ∈ S ↔ e p ∈ T) →
      ∑' p, S.indicator F p = κ * ∑' p, T.indicator G p := by
    intro S T hST
    rw [← e.tsum_eq (f := T.indicator G), ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    by_cases h : p ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hST p).1 h), hFe]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hST p).2 h), mul_zero]
  have hcop : ∀ p : ℤ × ℤ, p ∈ {p : ℤ × ℤ | IsCoprime p.1 p.2} ↔ e p ∈ coprimePairs 1 := by
    intro p
    simp only [Set.mem_ofPred_eq, coprimePairs, e, Equiv.coe_fn_mk, Nat.cast_one, one_dvd, true_and,
      IsCoprime.neg_right_iff]
    exact ⟨IsCoprime.symm, IsCoprime.symm⟩
  have hpos : ∀ p : ℤ × ℤ, p ∈ {p : ℤ × ℤ | 0 < p.2 ∧ IsCoprime p.1 p.2} ↔
      e p ∈ posCoprimePairs 1 := by
    intro p
    simp only [Set.mem_ofPred_eq, posCoprimePairs, e, Equiv.coe_fn_mk, Nat.cast_one, one_dvd,
      true_and, IsCoprime.neg_right_iff]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  have hFa : κ * G (0, 1) = (a : ℂ) ^ (-s) := by
    have := hFe (-1, 0)
    simp only [e, Equiv.coe_fn_mk, neg_neg] at this
    rw [← this, hF]
    simp
  -- Item 2.
  have hz :
      LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) (2 * s) = riemannZeta (2 * s) := by
    rw [show (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) = 1 from
      funext fun n => MulChar.one_apply (isUnit_of_subsingleton _)]
    exact LSeries_one_eq_riemannZeta (by simp; linarith)
  have hlevel : (coprimeToLevelPairs 1).indicator G = G := by
    funext p
    by_cases hp : p = (0, 0)
    · subst hp; simp [G, oggTerm_zero τ hs0]
    · rw [Set.indicator_of_mem]
      simp [coprimeToLevelPairs, hp, isCoprime_one_right]
  have item2 : ∑' p, F p =
      riemannZeta (2 * s) * ∑' p, {p : ℤ × ℤ | IsCoprime p.1 p.2}.indicator F p := by
    have h := LSeries_one_mul_tsum_coprimePairs 1 hτ hs
    rw [hlevel] at h
    rw [transport _ _ hcop, show (fun p => F p) = fun p => κ * G (e p) from funext hFe,
      tsum_mul_left, e.tsum_eq (f := G), ← h, hz]
    ring
  -- Item 3.
  have item3 : (1 / 2 : ℂ) * ∑' p, {p : ℤ × ℤ | IsCoprime p.1 p.2}.indicator F p =
      (a : ℂ) ^ (-s) + ∑' p, {p : ℤ × ℤ | 0 < p.2 ∧ IsCoprime p.1 p.2}.indicator F p := by
    rw [transport _ _ hcop, transport _ _ hpos, ← two_mul_eisensteinSeriesGamma0 1 hτ hs,
      eisensteinSeriesGamma0_eq hτ s, ← hFa]
    ring
  -- Item 1.
  have hFneg : ∀ p, F (-p) = F p := by
    intro p
    simp only [hF, Prod.fst_neg, Prod.snd_neg]
    congr 2
    ring
  set S : Set (ℤ × ℤ) := {p | p.2 = 0}
  set P : Set (ℤ × ℤ) := {p | 0 < p.2}
  set N : Set (ℤ × ℤ) := {p | p.2 < 0}
  have hsplit : ∑' p, F p =
      ∑' p, S.indicator F p + (∑' p, P.indicator F p + ∑' p, N.indicator F p) := by
    rw [← (hFs.indicator P).tsum_add (hFs.indicator N), ← (hFs.indicator S).tsum_add
      ((hFs.indicator P).add (hFs.indicator N))]
    refine tsum_congr fun p => ?_
    simp only [Set.indicator_apply, S, P, N, Set.mem_ofPred_eq]
    rcases lt_trichotomy p.2 0 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hNP : ∑' p, N.indicator F p = ∑' p, P.indicator F p := by
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq (f := N.indicator F)]
    refine tsum_congr fun p => ?_
    simp only [Equiv.neg_apply, Set.indicator_apply, N, P, Set.mem_ofPred_eq, Prod.snd_neg,
      Left.neg_neg_iff, hFneg]
  have hinj : Function.Injective fun m : ℤ => ((m, 0) : ℤ × ℤ) := fun m n h => by
    simpa using congrArg Prod.fst h
  have hS : ∑' p, S.indicator F p = ∑' m : ℤ, F (m, 0) := by
    rw [← hinj.tsum_eq (f := S.indicator F)]
    · refine tsum_congr fun m => ?_
      simp [S]
    · intro p hp
      have h2 : p.2 = 0 := by
        by_contra h
        exact hp (Set.indicator_of_notMem h _)
      exact ⟨p.1, by ext <;> simp [h2]⟩
  have hF0 : F (0, 0) = 0 := by
    simp [hF, Complex.zero_cpow (neg_ne_zero.2 hs0)]
  have hFm : ∀ n : ℕ, F ((n : ℤ), 0) = (a : ℂ) ^ (-s) * (n : ℂ) ^ (-(2 * s)) := by
    intro n
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
    have h : ((a * (n : ℤ) ^ 2 + b * n * 0 + c * 0 ^ 2 : ℤ) : ℂ) =
        (((a : ℝ) : ℂ) * (((n ^ 2 : ℕ) : ℝ) : ℂ)) := by push_cast; ring
    simp only [hF]
    rw [h, Complex.mul_cpow_ofReal_nonneg ha' (by positivity), Complex.ofReal_natCast,
      Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.ofReal_intCast]
    congr 2
    push_cast
    ring
  have hrow : ∑' m : ℤ, F (m, 0) = 2 * ((a : ℂ) ^ (-s) * riemannZeta (2 * s)) := by
    have heven : Function.Even fun m : ℤ => F (m, 0) := fun m => by
      simpa using hFneg (m, 0)
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (hFs.comp_injective hinj), hF0, zero_add,
      two_nsmul, ← two_mul]
    congr 1
    rw [show (fun n : ℕ+ => F (((n : ℕ) : ℤ), 0)) =
        fun n : ℕ+ => (a : ℂ) ^ (-s) * (n : ℂ) ^ (-(2 * s)) from funext fun n => hFm n,
      tsum_mul_left]
    congr 1
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℂ) ^ (-(2 * s))),
      zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith)]
    refine tsum_congr fun n => ?_
    rw [Complex.cpow_neg, one_div]
    push_cast
    ring_nf
  have item1 : (1 / 2 : ℂ) * ∑' p, F p =
      (a : ℂ) ^ (-s) * riemannZeta (2 * s) + ∑' p, P.indicator F p := by
    rw [hsplit, hNP, hS, hrow]
    ring
  exact ⟨hFs, item1, item2, item3⟩

end MetaMathlibExt
