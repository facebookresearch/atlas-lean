/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs

@[expose] public section

/-!
# Graeffe root squaring and the mod 4 congruence (Dimitrov, Lemma 2.1)

For `P ∈ ℤ[X]` write `P = E(X²) + X·O(X²)` and set `graeffe P = (-1)ⁿ (E² - X·O²)`,
`n = deg P`, so that `graeffe P (X²) = (-1)ⁿ P(X) P(-X)`. For monic `P` the roots of
`graeffe P` are the squares of the roots of `P`. Modulo `2`, `E² ≡ E(X²)` gives
`graeffe P ≡ P`, and squaring a congruence modulo `2` gives one modulo `4`, whence
`graeffe (graeffe P) ≡ graeffe P (mod 4)`.

Reference: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545, Lemma 2.1.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus
open Polynomial

/-- The even part `E` of `P`: `E.coeff n = P.coeff (2 * n)`. -/
private noncomputable def evenPart (P : ℤ[X]) : ℤ[X] := contract 2 P

/-- The odd part `O` of `P`: `O.coeff n = P.coeff (2 * n + 1)`. -/
private noncomputable def oddPart (P : ℤ[X]) : ℤ[X] := contract 2 P.divX

/-- Coefficients of the even part. -/
private theorem coeff_evenPart (P : ℤ[X]) (n : ℕ) : (evenPart P).coeff n = P.coeff (2 * n) := by
  rw [evenPart, coeff_contract two_ne_zero, mul_comm]

/-- Coefficients of the odd part. -/
private theorem coeff_oddPart (P : ℤ[X]) (n : ℕ) : (oddPart P).coeff n = P.coeff (2 * n + 1) := by
  rw [oddPart, coeff_contract two_ne_zero, coeff_divX, mul_comm]

/-- The decomposition `P = E(X²) + X·O(X²)`. -/
private theorem expand_evenPart_add (P : ℤ[X]) :
    expand ℤ 2 (evenPart P) + X * expand ℤ 2 (oddPart P) = P := by
  ext n
  rcases n with _ | n
  · simp [coeff_expand two_pos, coeff_evenPart]
  · rw [coeff_add, coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : ¬ 2 ∣ 2 * k + 1 := by omega
      simp [h1, coeff_oddPart, Nat.mul_div_cancel_left k two_pos]
    · have h1 : 2 ∣ 2 * k + 1 + 1 := by omega
      have h2 : ¬ 2 ∣ 2 * k + 1 := by omega
      have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      simp [h1, h2, h3, coeff_evenPart]
      ring_nf

/-- **Graeffe root-squaring transform.** For $P \in \mathbb{Z}[X]$ write
$P = E(X^2) + X \cdot O(X^2)$, where the coefficient of $X^k$ in $E$ is that of $X^{2k}$ in $P$ and
the coefficient of $X^k$ in $O$ is that of $X^{2k+1}$ in $P$; then
$\operatorname{graeffe}(P) = (-1)^n (E^2 - X \cdot O^2)$, where $n$ is the degree of $P$ ($n = 0$
when $P = 0$). -/
noncomputable def graeffe (P : ℤ[X]) : ℤ[X] :=
  (-1) ^ P.natDegree * (contract 2 P ^ 2 - X * contract 2 P.divX ^ 2)

private theorem graeffe_eq (P : ℤ[X]) :
    graeffe P = (-1) ^ P.natDegree * (evenPart P ^ 2 - X * oddPart P ^ 2) :=
  rfl

/-- A polynomial in `X²` is invariant under `X ↦ -X`. -/
private theorem expand_comp_neg_X (f : ℤ[X]) : (expand ℤ 2 f).comp (-X) = expand ℤ 2 f := by
  rw [expand_eq_comp_X_pow, comp_assoc]
  simp

/-- The defining identity `G(P)(X²) = (-1)ⁿ P(X) P(-X)`. -/
private theorem graeffe_comp_X_sq (P : ℤ[X]) :
    (graeffe P).comp (X ^ 2) = (-1) ^ P.natDegree * (P * P.comp (-X)) := by
  have hP := (expand_evenPart_add P).symm
  set E := evenPart P
  set O := oddPart P
  have hneg : P.comp (-X) = expand ℤ 2 E - X * expand ℤ 2 O := by
    conv_lhs => rw [hP]
    simp [add_comp, mul_comp, expand_comp_neg_X]
    ring
  have key : P * P.comp (-X) = (expand ℤ 2 E) ^ 2 - X ^ 2 * (expand ℤ 2 O) ^ 2 := by
    rw [hneg]
    nth_rw 1 [hP]
    ring
  rw [key, graeffe_eq]
  simp [mul_comp, sub_comp, pow_comp, expand_eq_comp_X_pow]
  rfl

/-- The Graeffe transform of a monic $P \in \mathbb{Z}[X]$ is monic of the same degree as $P$. -/
theorem graeffe_monic {P : ℤ[X]} (hP : P.Monic) :
    (graeffe P).Monic ∧ (graeffe P).natDegree = P.natDegree := by
  have h := graeffe_comp_X_sq P
  have hX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by simp
  have hnegX : (-X : ℤ[X]).natDegree = 1 := by simp
  have hPn : (P.comp (-X)).natDegree = P.natDegree := by
    rw [natDegree_comp, hnegX, mul_one]
  have hPl : (P.comp (-X)).leadingCoeff = (-1) ^ P.natDegree := by
    rw [leadingCoeff_comp (by rw [hnegX]; exact one_ne_zero), hP.leadingCoeff, one_mul]
    simp
  have hsgn : ((-1 : ℤ[X]) ^ P.natDegree).leadingCoeff = (-1) ^ P.natDegree := by
    simp
  have hsgnd : ((-1 : ℤ[X]) ^ P.natDegree).natDegree = 0 := by simp
  have hl : ((graeffe P).comp (X ^ 2)).leadingCoeff = 1 := by
    rw [h, leadingCoeff_mul, leadingCoeff_mul, hsgn, hPl, hP.leadingCoeff, one_mul,
      ← mul_pow]
    norm_num
  have hd : ((graeffe P).comp (X ^ 2)).natDegree = 2 * P.natDegree := by
    rw [h, natDegree_mul, natDegree_mul, hsgnd, hPn]
    · ring
    · exact hP.ne_zero
    · intro h0; rw [h0] at hPl; simp at hPl; exact absurd hPl.symm (pow_ne_zero _ (by norm_num))
    · simp
    · exact mul_ne_zero hP.ne_zero (fun h0 => by
      rw [h0] at hPl; simp at hPl; exact absurd hPl.symm (pow_ne_zero _ (by norm_num)))
  rw [leadingCoeff_comp (by rw [hX2]; exact two_ne_zero)] at hl
  rw [natDegree_comp, hX2] at hd
  refine ⟨?_, by omega⟩
  simp only [leadingCoeff_X_pow, one_pow, mul_one] at hl
  exact hl

/-- For monic $P \in \mathbb{Z}[X]$, the multiset of complex roots of $\operatorname{graeffe}(P)$ is
the image under $z \mapsto z^2$ of the multiset of complex roots of $P$. -/
theorem graeffe_roots {P : ℤ[X]} (hP : P.Monic) :
    ((graeffe P).map (Int.castRingHom ℂ)).roots =
      (P.map (Int.castRingHom ℂ)).roots.map (· ^ 2) := by
  set φ := Int.castRingHom ℂ
  set s := (P.map φ).roots
  have hPm : (P.map φ).Monic := hP.map φ
  have hprod : (s.map fun a => X - C a).prod = P.map φ :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm IsAlgClosed.card_roots_eq_natDegree
  have hcard : s.card = P.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hP.natDegree_map]
  set T := ((s.map (· ^ 2)).map fun a => X - C a).prod
  suffices hT : (graeffe P).map φ = T by
    rw [hT, roots_multiset_prod_X_sub_C]
  apply expand_injective two_pos
  have h1 : expand ℂ 2 ((graeffe P).map φ) =
      (-1) ^ P.natDegree * (P.map φ * (P.map φ).comp (-X)) := by
    rw [← map_expand, expand_eq_comp_X_pow, graeffe_comp_X_sq]
    simp [map_comp]
  have hneg : ∀ f : ℂ → ℂ[X], (-1) ^ s.card * (s.map f).prod = (s.map fun a => -f a).prod := by
    intro f
    rw [← Multiset.card_map f s, ← Multiset.prod_map_neg, Multiset.map_map]
    rfl
  rw [h1, ← hprod, multiset_prod_comp, ← hcard, Multiset.map_map, ← Multiset.prod_map_mul,
    hneg, expand_eq_comp_X_pow, multiset_prod_comp, Multiset.map_map,
    Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply, sub_comp, X_comp, C_comp, map_pow, pow_comp]
  ring

/-- Integer polynomials that agree modulo `2` differ by `2 * D`. -/
private theorem exists_eq_add_two_mul_of_map_eq {a b : ℤ[X]}
    (h : a.map (Int.castRingHom (ZMod 2)) = b.map (Int.castRingHom (ZMod 2))) :
    ∃ D : ℤ[X], a = b + 2 * D := by
  have hdvd : C (2 : ℤ) ∣ a - b := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun f => f.coeff i) h
    simp only [coeff_map, eq_intCast] at this
    have h2 : ((a - b).coeff i : ZMod 2) = 0 := by
      rw [coeff_sub, Int.cast_sub, this, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  obtain ⟨D, hD⟩ := hdvd
  refine ⟨D, ?_⟩
  have : (C (2 : ℤ)) = 2 := rfl
  rw [this] at hD
  linear_combination hD

/-- `G(P) ≡ P (mod 2)`. -/
private theorem graeffe_modEq_two (P : ℤ[X]) : ∃ D : ℤ[X], graeffe P = P + 2 * D := by
  apply exists_eq_add_two_mul_of_map_eq
  set φ := Int.castRingHom (ZMod 2)
  have hP := expand_evenPart_add P
  have hm : P.map φ = expand (ZMod 2) 2 ((evenPart P).map φ) +
      X * expand (ZMod 2) 2 ((oddPart P).map φ) := by
    conv_lhs => rw [← hP]
    simp [map_expand]
  have hsq : ∀ f : (ZMod 2)[X], f ^ 2 = expand (ZMod 2) 2 f := fun f =>
    (ZMod.expand_card f).symm
  rw [hm, graeffe_eq]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_sub, map_X]
  rw [CharTwo.neg_eq, one_pow, one_mul, hsq, hsq, CharTwo.sub_eq_add]

/-- If `P ≡ Q (mod 2)` and `deg P = deg Q`, then `G(P) ≡ G(Q) (mod 4)`. -/
private theorem graeffe_modEq_four {P Q : ℤ[X]} (hdeg : P.natDegree = Q.natDegree)
    (h : ∃ D : ℤ[X], Q = P + 2 * D) : ∃ D : ℤ[X], graeffe Q = graeffe P + 4 * D := by
  obtain ⟨D, rfl⟩ := h
  have hE : evenPart (P + 2 * D) = evenPart P + 2 * evenPart D := by
    ext n; simp [coeff_evenPart]
  have hO : oddPart (P + 2 * D) = oddPart P + 2 * oddPart D := by
    ext n; simp [coeff_oddPart]
  refine ⟨(-1) ^ P.natDegree * (evenPart P * evenPart D + evenPart D ^ 2 -
    X * (oddPart P * oddPart D + oddPart D ^ 2)), ?_⟩
  rw [graeffe_eq, graeffe_eq, ← hdeg, hE, hO]
  ring

/-- For monic $P \in \mathbb{Z}[X]$,
$\operatorname{graeffe}(\operatorname{graeffe}(P)) \equiv \operatorname{graeffe}(P) \pmod 4$: there
is $D \in \mathbb{Z}[X]$ with
$\operatorname{graeffe}(\operatorname{graeffe}(P)) = \operatorname{graeffe}(P) + 4D$.

Source: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545, Lemma 2.1. -/
theorem graeffe_graeffe_modEq_four {P : ℤ[X]} (hP : P.Monic) :
    ∃ D : ℤ[X], graeffe (graeffe P) = graeffe P + 4 * D :=
  graeffe_modEq_four (graeffe_monic hP).2.symm (graeffe_modEq_two P)

end MathlibExt.NumberTheory.SchinzelZassenhaus
