/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Div
import Mathlib

/-! # The four signed fibers of a split quadratic algebra -/
namespace MetaMathlibExt
namespace ShiftedSquareSigns
noncomputable section
open Polynomial Finset
private variable {p : ℕ} [Fact p.Prime]

private abbrev F (p : ℕ) :=
  ZMod p

private abbrev ch (x : F p) :=
  quadraticChar (F p) x

private abbrev sg (s : ℤ) :=
  s = 1 ∨ s = -1

private abbrev expn (p : ℕ) :=
  (p - 1) / 2

private def cell (b : F p) (s t : ℤ) : Finset (F p) :=
  univ.filter (fun x ↦ ch (x - b) = s ∧ ch (x + b) = t)

private lemma n2 (P : p ≠ 2) : (2 : F p) ≠ 0 := by
  have H : ¬p ∣ 2 := fun h ↦ P ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h);
  exact_mod_cast mt (CharP.cast_eq_zero_iff (F p) p 2).mp H

private lemma op (P : p ≠ 2) : p = 1 + 2 * expn p := by
  obtain ⟨k, K⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two P; unfold expn; omega

private lemma castS (P : p ≠ 2) (x : F p) (s : ℤ) (S : sg s) :
    x ^ expn p = (s : F p) ↔ ch x = s := by
  have J : ((ch x : ℤ) : F p) = x ^ expn p := by
    rw [quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n]; exact P),
      ZMod.card];
    have := op P; congr 1; dsimp [expn]; omega
  rw [← J]; by_cases Z : x = 0
  · subst x; rcases S with rfl | rfl <;> simp
  rcases (show ch x = 1 ∨ ch x = -1 from quadraticChar_dichotomy Z) with H | H <;>
          rcases S with rfl | rfl <;>
        rw [H] <;>
      norm_num <;>
    first
    | exact fun h ↦ n2 P (by linear_combination h)
    | exact fun h ↦ n2 P (by linear_combination -h)

private lemma corr (P : p ≠ 2) (b : F p) (B : b ≠ 0) :
    ∑ g : F p, ch (g - b) * ch (g + b) = -1 := by
  let a := 2 * b; have A : a ≠ 0 := mul_ne_zero (n2 P) B; let f (g : F p) := b - a * g
  have L : Function.Bijective f := (Equiv.subLeft b).bijective.comp (mulLeft_bijective₀ a A)
  have term (g : F p) : ch (f g - b) * ch (f g + b) = ch (-1 : F p) * (ch g * ch (1 - g)) := by
    have U : f g - b = (-1) * (a * g) := by dsimp [f]; ring
    have V : f g + b = a * (1 - g) := by dsimp [f, a]; ring
    rw [U, V]; unfold ch; simp only [map_mul];
    linear_combination
      (quadraticChar (F p) (-1)) * (quadraticChar (F p) g) * (quadraticChar (F p) (1 - g)) *
        (quadraticChar_sq_one A)
  have E := Equiv.sum_comp (Equiv.ofBijective f L) (fun g ↦ ch (g - b) * ch (g + b));
  change ∑ g, ch (f g - b) * ch (f g + b) = _ at E; rw [← E]; simp_rw [term]; rw [← mul_sum];
  change ch (-1 : F p) * jacobiSum (quadraticChar (F p)) (quadraticChar (F p)) = -1
  have J :=
    jacobiSum_nontrivial_inv
      (quadraticChar_ne_one (F := F p) (by rw [ZMod.ringChar_zmod_n]; exact P));
  rw [(quadraticChar_isQuadratic (F p)).inv] at J; rw [J];
  have Z := quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero (α := F p)));
  change ch (-1 : F p) ^ 2 = 1 at Z; linear_combination -Z

private lemma census (P : p ≠ 2) (b : F p) (B : b ≠ 0) (s t : ℤ) (S : sg s) (T : sg t) :
    4 * ((cell b s t).card : ℤ) = p - 2 - s * ch (-2 * b) - t * ch (2 * b) - s * t := by
  classical
  have V : b ≠ -b := by intro h; exact mul_ne_zero (n2 P) B (by linear_combination h)
  have E (g : F p) :
    4 * (if ch (g - b) = s ∧ ch (g + b) = t then (1 : ℤ) else 0) =
      (1 + s * ch (g - b)) * (1 + t * ch (g + b)) -
          (if g = b then 1 + t * ch (2 * b) else 0) -
        (if g = -b then 1 + s * ch (-2 * b) else 0) := by
    by_cases H : g = b
    · subst g; rcases S with rfl | rfl <;> simp [V, ← two_mul]
    by_cases J : g = -b
    · subst g; rcases T with rfl | rfl <;> simp [V.symm, show -b - b = -2 * b by ring]
    have A : g - b ≠ 0 := sub_ne_zero.mpr H;
    have C : g + b ≠ 0 := fun U ↦ J (eq_neg_of_add_eq_zero_left U)
    rcases quadraticChar_dichotomy A with Z | Z <;>
              rcases quadraticChar_dichotomy C with W | W <;>
            rcases S with rfl | rfl <;>
          rcases T with rfl | rfl <;>
        simp [ch, Z, W, H, J]
  have Z : ∑ g : F p, ch (g - b) = 0 :=
    ((Equiv.subRight b).sum_comp ch).trans
      (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact P))
  have W : ∑ g : F p, ch (g + b) = 0 :=
    (Equiv.sum_comp (Equiv.addRight b) ch).trans
      (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact P))
  have V := Finset.sum_congr (s₁ := univ) rfl (fun g _ ↦ E g); rw [← mul_sum, sum_boole] at V;
  change 4 * ((cell b s t).card : ℤ) = _ at V
  have U (g : F p) :
    (1 + s * ch (g - b)) * (1 + t * ch (g + b)) =
      1 + s * ch (g - b) + t * ch (g + b) + (s * t) * (ch (g - b) * ch (g + b)) :=
    by ring
  simp_rw [U] at V;
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Z, W, mul_zero, add_zero, corr P b B, sum_ite_eq', mem_univ,
    ite_true] at V;
  omega

private lemma powP (_P : p ≠ 2) (b : F p) (z : (F p)[X]) : (z - C b) ^ p = z ^ p - C b := by
  rw [sub_pow_char, ← map_pow, ZMod.pow_card]

private lemma compP (P : p ≠ 2) (b : F p) :
    ((X - C b) : (F p)[X]) * ((X - C b) ^ (2 * expn p) - 1) = X ^ p - X := by
  rw [mul_sub, mul_one, ← pow_succ', show 2 * expn p + 1 = p by have := op P; omega, powP P];
  ring

private lemma prodId (P : p ≠ 2) (b : F p) :
    let A := (X - C b : (F p)[X]) ^ expn p;
    let B := (X + C b : (F p)[X]) ^ expn p;
    (X ^ 2 - C (b ^ 2)) * (A - B) * (A + B) = C (2 * b) * (X ^ p - X) :=
  by
  intro A B; have L := compP P b; have R := compP P (-b);
  rw [map_neg, sub_neg_eq_add] at R; rw [map_mul, map_ofNat, map_pow]; dsimp [A, B];
  simp only [two_mul, pow_add] at L R; linear_combination (X + C b) * L - (X - C b) * R

private lemma gcdShape (P : p ≠ 2) (b : F p) (s t : ℤ) (S : sg s) (T : sg t) :
    let A := (X - C b : (F p)[X]) ^ expn p - C (s : F p);
    let B := (X + C b : (F p)[X]) ^ expn p - C (t : F p);
    gcd A B = ∏ g ∈ cell b s t, (X - C g) := by
  intro A B; let G := gcd A B;
  have S2 : (C (s : F p) : (F p)[X]) ^ 2 = 1 := by rcases S with rfl | rfl <;> simp
  have D : A ∣ (X ^ p - X : (F p)[X]) := by
    use (X - C b) * ((X - C b) ^ expn p + C (s : F p)); rw [← compP P b]; dsimp [A];
    rw [two_mul, pow_add]; linear_combination (X - C b) * S2
  have DG : G ∣ (X ^ p - X : (F p)[X]) := (gcd_dvd_left A B).trans D;
  have N := Polynomial.X_pow_sub_X_ne_zero (R := F p) (Fact.out : Nat.Prime p).one_lt;
  have G0 := ne_zero_of_dvd_ne_zero N DG;
  have mon : G.Monic := by
    have Z := Polynomial.monic_normalize G0;
    change (normalize (gcd A B)).Monic at Z; rw [_root_.normalize_gcd] at Z; exact Z
  have R : (X ^ p - X : (F p)[X]).roots = univ.val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (F p)
  have spl : (X ^ p - X : (F p)[X]).Splits := by
    rw [splits_iff_card_roots, R, natDegree_X_pow_sub_X (Fact.out : Nat.Prime p).one_lt]; simp
  have gr : G.roots ≤ univ.val := R ▸ Polynomial.roots.le_of_dvd N DG;
  have H : G.roots = (cell b s t).val := by
    apply (Multiset.Nodup.ext (Multiset.nodup_of_le gr univ.nodup) (cell b s t).nodup).mpr;
    intro u
    rw [mem_roots G0, ← dvd_iff_isRoot, _root_.dvd_gcd_iff, dvd_iff_isRoot, dvd_iff_isRoot];
    simp only [Polynomial.IsRoot, A, B, eval_sub, eval_add, eval_pow, eval_X, eval_C,
      sub_eq_zero, cell, Finset.mem_val, mem_filter, mem_univ, true_and, castS P _ _ S,
      castS P _ _ T]
  change G = _; rw [(spl.of_dvd N DG).eq_prod_roots_of_monic mon, H]; rfl

private lemma remPoly (P : p ≠ 2) (b g : F p) (B : b ≠ 0) (s t : ℤ) (S : sg s) (T : sg t)
    (G : g ∈ cell b s t) :
    let mu := ((s : F p) + (t : F p)) / 2;
    let nu := ((s : F p) - (t : F p)) / (2 * b);
    ((C g - X) ^ expn p) %ₘ (X ^ 2 - C (b ^ 2)) = C mu + C nu * X := by
  intro mu nu; obtain ⟨L, R⟩ : ch (g - b) = s ∧ ch (g + b) = t := (mem_filter.mp G).2;
  let z := (C g - X) ^ expn p - (C mu + C nu * X);
  have Z : IsCoprime (X - C b) (X - C (-b)) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr
        (by intro e; exact mul_ne_zero (n2 P) B (by linear_combination e)))
  have K : (X ^ 2 - C (b ^ 2)) ∣ z := by
    rw [show (X ^ 2 - C (b ^ 2)) = (X - C b) * (X - C (-b)) by rw [map_neg, map_pow]; ring];
    apply Z.mul_dvd <;> rw [dvd_iff_isRoot] <;> dsimp [IsRoot, z] <;>
        simp only [eval_sub, eval_pow, eval_C, eval_X, eval_add, eval_mul, sub_neg_eq_add] <;>
      first
      | (rw [(castS P _ _ S).mpr L]; dsimp [mu, nu]; field_simp [n2 P, B]; ring)
      | (rw [(castS P _ _ T).mpr R]; dsimp [mu, nu]; field_simp [n2 P, B]; ring)
  have mon : (X ^ 2 - C (b ^ 2)).Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0);
  rw [Polynomial.modByMonic_eq_of_dvd_sub mon K];
  apply (Polynomial.modByMonic_eq_self_iff mon).mpr;
  rw [degree_X_pow_sub_C (by decide : 0 < 2)]; compute_degree ; norm_num

end
end ShiftedSquareSigns
open ShiftedSquareSigns Polynomial Finset

/-- **The four signed fibers of the shifted square-root split.**

Over a field of odd prime order, fix a nonzero element $b$. For signs $s,t$, group the
shifts $g$ by the two quadratic characters at $g-b$ and $g+b$. The corresponding monic gcd
splits into simple linear factors. Four times its degree is
$p-2-s\chi(-2b)-t\chi(2b)-st$. The two zero arguments belong to none of the four groups.
Modulo $X^2-b^2$ the remainder of $(g-X)^{(p-1)/2}$ has constant coefficient $(s+t)/2$
and linear coefficient $(s-t)/(2b)$. The sum and difference of the two shifted powers,
multiplied together and by $X^2-b^2$, give $2b(X^p-X)$.

Source: Victor Shoup, [A Computational Introduction to Number Theory and Algebra](https://shoup.net/ntb/ntb-v2.pdf#page=372),
second edition, §12.5, Exercise 12.9(a–b), p. 354. A calculation in the split quadratic
algebra is posed as an exercise; the four signed degrees are derived here. -/
public theorem signed_fibers_of_the_shifted_square_root_split (p : ℕ) [Fact p.Prime]
    (P : p ≠ 2) (b : ZMod p) (B : b ≠ 0) (s t : ℤ) (S : s = 1 ∨ s = -1) (T : t = 1 ∨ t = -1) :
    let e := (p - 1) / 2;
    let chi := quadraticChar (ZMod p);
    let U := univ.filter (fun g : ZMod p ↦ chi (g - b) = s ∧ chi (g + b) = t);
    let A : (ZMod p)[X] := (X - C b) ^ e;
    let D : (ZMod p)[X] := (X + C b) ^ e;
    let G := (GCDMonoid.gcd (A - C (s : ZMod p)) (D - C (t : ZMod p)) : (ZMod p)[X])
    G = (U.prod (fun g : ZMod p ↦ (Polynomial.X : (ZMod p)[X]) - Polynomial.C g)) ∧
      G.natDegree = U.card ∧
        4 * (G.natDegree : ℤ) = p - 2 - s * chi (-2 * b) - t * chi (2 * b) - s * t ∧
          (∀ g ∈ U,
              ((C g - X) ^ e) %ₘ (X ^ 2 - C (b ^ 2)) =
                C ((s + t : ZMod p) / 2) + C ((s - t : ZMod p) / (2 * b)) * X) ∧
            (X ^ 2 - C (b ^ 2)) * (A - D) * (A + D) = C (2 * b) * (X ^ p - X) := by
  intro e chi U A D G;
  have H : G = U.prod (fun g : ZMod p ↦ (Polynomial.X : (ZMod p)[X]) - Polynomial.C g) :=
    gcdShape P b s t S T;
  have W : G.natDegree = U.card := by
    rw [H, natDegree_prod_of_monic _ _ (fun g _ ↦ monic_X_sub_C g)]; simp
  exact ⟨H, W, W ▸ census P b B s t S T, fun g K ↦ remPoly P b g B s t S T K, prodId P b⟩

end MetaMathlibExt
