/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib

/-! # The Kloosterman values modulo seven -/

namespace MetaMathlibExt
open Finset Polynomial
private instance primeSevenKloosterman : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private instance primeThreeKloosterman : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private abbrev F :=
  ZMod 7

private noncomputable def K (a b : F) :=
  ∑ j : Fin 6,
    let x := ((j.val + 1 : ℕ) : F)
    ZMod.stdAddChar (a * x + b * x⁻¹)

private def args (a b : F) :=
  (List.finRange 6).map fun j ↦
    let x := ((j.val + 1 : ℕ) : F)
    a * x + b * x⁻¹

private def terms (t : F) : List F :=
  ![[], [1, 2, 5, 6, 1, 6], [1, 6, 3, 3, 4, 4], [0, 0, 3, 3, 4, 4], [2, 2, 5, 5, 3, 4],
      [0, 0, 1, 1, 6, 6], [0, 0, 2, 2, 5, 5]]
    ⟨t.val, t.val_lt⟩

private noncomputable def atK (t : F) :=
  ((terms t).map (ZMod.stdAddChar : AddChar F ℂ)).sum

private theorem values (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : K a b = atK (a * b) := by
  have perms : ∀ a b : F, a ≠ 0 → b ≠ 0 → (args a b).Perm (terms (a * b)) := by decide +kernel
  unfold atK; rw [← ((perms a b ha hb).map (ZMod.stdAddChar : AddChar F ℂ)).sum_eq];
  simp [K, args, List.finRange_succ, Fin.sum_univ_succ]; rfl

private noncomputable def ζ : ℂ :=
  ZMod.stdAddChar (1 : F)

private theorem prim : IsPrimitiveRoot ζ 7 := by
  have h := ZMod.stdAddChar_coe (N := 7) (1 : ℤ)
  have e : ζ = Complex.exp (2 * Real.pi * Complex.I / 7) := by simpa [ζ] using h
  rw [e]; exact Complex.isPrimitiveRoot_exp 7 (by decide)

private theorem charPow (x : F) : ZMod.stdAddChar x = ζ ^ x.val := by
  have e : x.val • (1 : F) = x := by simp
  exact
    (congrArg ZMod.stdAddChar e.symm).trans
      ((ZMod.stdAddChar : AddChar F ℂ).map_nsmul_eq_pow x.val (1 : F))

private theorem atList :
    ∀ i : Fin 6,
      atK ((i.val + 1 : ℕ) : F) =
        ![(2 * ζ + ζ ^ 2 + ζ ^ 5 + 2 * ζ ^ 6), (ζ + 2 * ζ ^ 3 + 2 * ζ ^ 4 + ζ ^ 6),
            (2 + 2 * ζ ^ 3 + 2 * ζ ^ 4), (2 * ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + 2 * ζ ^ 5),
            (2 + 2 * ζ + 2 * ζ ^ 6), (2 + 2 * ζ ^ 2 + 2 * ζ ^ 5)]
          i := by
  intro i; fin_cases i
  · change
      ZMod.stdAddChar (1 : F) +
          (ZMod.stdAddChar (2 : F) +
            (ZMod.stdAddChar (5 : F) +
              (ZMod.stdAddChar (6 : F) +
                (ZMod.stdAddChar (1 : F) + (ZMod.stdAddChar (6 : F) + 0))))) =
        _
    simp only [charPow];
    change
      ζ ^ 1 + (ζ ^ 2 + (ζ ^ 5 + (ζ ^ 6 + (ζ ^ 1 + (ζ ^ 6 + 0))))) =
        (2 * ζ + ζ ^ 2 + ζ ^ 5 + 2 * ζ ^ 6);
    ring
  · change
      ZMod.stdAddChar (1 : F) +
          (ZMod.stdAddChar (6 : F) +
            (ZMod.stdAddChar (3 : F) +
              (ZMod.stdAddChar (3 : F) +
                (ZMod.stdAddChar (4 : F) + (ZMod.stdAddChar (4 : F) + 0))))) =
        _
    simp only [charPow];
    change
      ζ ^ 1 + (ζ ^ 6 + (ζ ^ 3 + (ζ ^ 3 + (ζ ^ 4 + (ζ ^ 4 + 0))))) =
        (ζ + 2 * ζ ^ 3 + 2 * ζ ^ 4 + ζ ^ 6);
    ring
  · change
      ZMod.stdAddChar (0 : F) +
          (ZMod.stdAddChar (0 : F) +
            (ZMod.stdAddChar (3 : F) +
              (ZMod.stdAddChar (3 : F) +
                (ZMod.stdAddChar (4 : F) + (ZMod.stdAddChar (4 : F) + 0))))) =
        _
    simp only [charPow];
    change
      ζ ^ 0 + (ζ ^ 0 + (ζ ^ 3 + (ζ ^ 3 + (ζ ^ 4 + (ζ ^ 4 + 0))))) =
        (2 + 2 * ζ ^ 3 + 2 * ζ ^ 4);
    ring
  · change
      ZMod.stdAddChar (2 : F) +
          (ZMod.stdAddChar (2 : F) +
            (ZMod.stdAddChar (5 : F) +
              (ZMod.stdAddChar (5 : F) +
                (ZMod.stdAddChar (3 : F) + (ZMod.stdAddChar (4 : F) + 0))))) =
        _
    simp only [charPow];
    change
      ζ ^ 2 + (ζ ^ 2 + (ζ ^ 5 + (ζ ^ 5 + (ζ ^ 3 + (ζ ^ 4 + 0))))) =
        (2 * ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + 2 * ζ ^ 5);
    ring
  · change
      ZMod.stdAddChar (0 : F) +
          (ZMod.stdAddChar (0 : F) +
            (ZMod.stdAddChar (1 : F) +
              (ZMod.stdAddChar (1 : F) +
                (ZMod.stdAddChar (6 : F) + (ZMod.stdAddChar (6 : F) + 0))))) =
        _
    simp only [charPow];
    change
      ζ ^ 0 + (ζ ^ 0 + (ζ ^ 1 + (ζ ^ 1 + (ζ ^ 6 + (ζ ^ 6 + 0))))) = (2 + 2 * ζ + 2 * ζ ^ 6);
    ring
  · change
      ZMod.stdAddChar (0 : F) +
          (ZMod.stdAddChar (0 : F) +
            (ZMod.stdAddChar (2 : F) +
              (ZMod.stdAddChar (2 : F) +
                (ZMod.stdAddChar (5 : F) + (ZMod.stdAddChar (5 : F) + 0))))) =
        _
    simp only [charPow];
    change
      ζ ^ 0 + (ζ ^ 0 + (ζ ^ 2 + (ζ ^ 2 + (ζ ^ 5 + (ζ ^ 5 + 0))))) =
        (2 + 2 * ζ ^ 2 + 2 * ζ ^ 5);
    ring

private abbrev sqv : Fin 3 → F :=
  ![1, 2, 4]

private abbrev nsv : Fin 3 → F :=
  ![3, 5, 6]

private theorem triples (y : ℂ) :
    (∏ i : Fin 3, (y - atK (sqv i))) = y ^ 3 + 3 * y ^ 2 - 4 * y - 13 ∧
      (∏ i : Fin 3, (y - atK (nsv i))) = y ^ 3 - 4 * y ^ 2 - 4 * y + 8 := by
  let z := ζ
  have rule : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0 := by
    have h := prim.geom_sum_eq_zero (by decide); norm_num [Finset.sum_range_succ] at h;
    linear_combination h
  constructor
  · change (y - atK 1) * ((y - atK 2) * ((y - atK 4) * 1)) = _
    rw [show atK 1 = _ from atList 0, show atK 2 = _ from atList 1,
      show atK 4 = _ from atList 3];
    change
      (y - (2 * z + z ^ 2 + z ^ 5 + 2 * z ^ 6)) *
          ((y - (z + 2 * z ^ 3 + 2 * z ^ 4 + z ^ 6)) *
            ((y - (2 * z ^ 2 + z ^ 3 + z ^ 4 + 2 * z ^ 5)) * 1)) =
        _;
    linear_combination
      ((13 - 13 * z - 4 * z ^ 4 - 7 * z ^ 6 + 3 * z ^ 7 - 10 * z ^ 8 - 7 * z ^ 9 -
                4 * z ^ 11) *
              y ^ 0 +
            (4 - 4 * z + 2 * z ^ 2 + 5 * z ^ 3 + 2 * z ^ 4 + 5 * z ^ 5 + 2 * z ^ 6) * y ^ 1 +
          (-3) * y ^ 2) *
        rule
  · change (y - atK 3) * ((y - atK 5) * ((y - atK 6) * 1)) = _
    rw [show atK 3 = _ from atList 2, show atK 5 = _ from atList 4,
      show atK 6 = _ from atList 5];
    change
      (y - (2 + 2 * z ^ 3 + 2 * z ^ 4)) *
          ((y - (2 + 2 * z + 2 * z ^ 6)) * ((y - (2 + 2 * z ^ 2 + 2 * z ^ 5)) * 1)) =
        _;
    linear_combination
      ((-16 + 8 * z - 8 * z ^ 3 - 8 * z ^ 5 - 8 * z ^ 6 + 8 * z ^ 7 - 8 * z ^ 9) * y ^ 0 +
            (16 - 8 * z + 4 * z ^ 3 + 4 * z ^ 5) * y ^ 1 +
          (-2) * y ^ 2) *
        rule

private noncomputable def polynomial (t : Bool) (R : Type*) [CommRing R] : R[X] :=
  if t then X ^ 3 + C 3 * X ^ 2 - C 4 * X - C 13 else X ^ 3 - C 4 * X ^ 2 - C 4 * X + C 8

private theorem mon (t : Bool) (R : Type*) [CommRing R] [Nontrivial R] :
    (polynomial t R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · cases t <;> unfold polynomial <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      compute_degree
  · cases t <;> norm_num [polynomial, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

private theorem irr (t : Bool) : Irreducible (polynomial t ℚ) := by
  have mapEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (polynomial t R).map f = polynomial t S := by
    cases t <;> simp [polynomial, Polynomial.C_ofNat]
  have red : Irreducible (polynomial t (ZMod 3)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have e : (polynomial t (ZMod 3)).natDegree = 3 := by
        cases t <;> simp only [polynomial, Bool.false_eq_true, ite_false, ite_true] <;>
          compute_degree!
      rw [e]; decide
    · intro x; change (polynomial t (ZMod 3)).eval x ≠ 0
      cases t <;> simp only [polynomial, Bool.false_eq_true, ite_false, ite_true, eval_add,
        eval_sub, eval_mul, eval_pow, eval_C, eval_X] <;> revert x <;> decide +kernel
  have h :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ (mon t ℤ)
      (by rw [mapEq]; exact red)
  have rat := ((mon t ℤ).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h
  rwa [mapEq] at rat

private def family (t : Bool) (j : Fin 3) : F :=
  if t then sqv j else nsv j

private abbrev polyVal (t : Bool) {R : Type*} [CommRing R] (x : R) :=
  if t then x ^ 3 + 3 * x ^ 2 - 4 * x - 13 else x ^ 3 - 4 * x ^ 2 - 4 * x + 8

private theorem prodF (t : Bool) (x : ℂ) :
    (∏ j : Fin 3, (x - atK (family t j))) = polyVal t x := by
  cases t
  · exact (triples x).2
  · exact (triples x).1

private theorem belongs (t : Bool) (j : Fin 3) : polyVal t (atK (family t j)) = 0 := by
  rw [← prodF]; exact prod_eq_zero (mem_univ j) (sub_self _)

private theorem familyMin (t : Bool) (j : Fin 3) :
    minpoly ℚ (atK (family t j)) = polynomial t ℚ := by
  symm; apply minpoly.eq_of_irreducible_of_monic (irr t) _ (mon t ℚ)
  have h := belongs t j; cases t <;> simpa [polynomial, polyVal] using h

private theorem atReal (u : F) : (atK u).im = 0 := by
  have perm : ∀ u : F, (terms u).Perm ((terms u).map Neg.neg) := by decide +kernel
  have eq (x : F) : (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [AddChar.map_neg_eq_inv];
    exact (Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle x))).symm
  apply Complex.conj_eq_iff_im.mp; unfold atK
  rw [map_list_sum, ((perm u).map (ZMod.stdAddChar : AddChar F ℂ)).sum_eq]
  simp only [List.map_map, Function.comp_def, eq]

private theorem realof (u : F) : ((atK u).re : ℂ) = atK u := by
  apply Complex.ext <;> simp [atReal]

private noncomputable def bounds (t : Bool) : Fin 3 → ℝ × ℝ :=
  if t then ![(-3, -5 / 2), (-5 / 2, -2), (2, 3)] else ![(-2, -1), (1, 2), (4, 9 / 2)]

private theorem brackets (t : Bool) (j : Fin 3) :
    ∃ k : Fin 3, (atK (family t k)).re ∈ Set.Ioo (bounds t j).1 (bounds t j).2 := by
  let f : ℝ → ℝ := polyVal t
  let a := (bounds t j).1
  let b := (bounds t j).2
  have ab : a ≤ b := by cases t <;> fin_cases j <;> norm_num [a, b, bounds]
  have sign : (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a) := by
    cases t <;> fin_cases j <;> norm_num [f, a, b, polyVal, bounds]
  have cont : Continuous f := by
    cases t <;> change Continuous (fun x : ℝ ↦ _) <;>
        simp only [polyVal, Bool.false_eq_true, ite_false, ite_true] <;>
      fun_prop
  have ex : 0 ∈ f '' Set.Ioo a b :=
    sign.elim (fun e ↦ intermediate_value_Ioo ab cont.continuousOn e)
      (fun e ↦ intermediate_value_Ioo' ab cont.continuousOn e)
  obtain ⟨r, hr, er⟩ := ex
  have ec : polyVal t (r : ℂ) = 0 := by
    cases t <;> dsimp [f, polyVal] at er ⊢ <;> exact_mod_cast er
  rw [← prodF, prod_eq_zero_iff] at ec; obtain ⟨k, _, ek⟩ := ec; refine ⟨k, ?_⟩
  rwa [← sub_eq_zero.mp ek, Complex.ofReal_re]

private theorem bound {t : Bool} (j : Fin 3) : ‖atK (family t j)‖ < 9 / 2 := by
  let r : ℝ := (atK (family t j)).re
  have lift : (r : ℂ) = atK (family t j) := realof _
  have eq := belongs t j; rw [← lift] at eq
  have E : polyVal t r = 0 := by cases t <;> dsimp [polyVal] at eq ⊢ <;> exact_mod_cast eq
  rw [← lift, Complex.norm_real, Real.norm_eq_abs, abs_lt];
  cases t <;> dsimp [polyVal] at E <;> constructor <;> by_contra! h <;>
    first
    | nlinarith [pow_nonneg (show 0 ≤ r - 9 / 2 by linarith) 3, sq_nonneg (r - 9 / 2)]
    | nlinarith [pow_nonneg (show 0 ≤ -9 / 2 - r by linarith) 3, sq_nonneg (-9 / 2 - r)]

private theorem cover (a : F) (h : a ≠ 0) : ∃ t : Bool, ∃ j : Fin 3, a = family t j :=
  (by decide +kernel : ∀ a : F, a ≠ 0 → ∃ t : Bool, ∃ j : Fin 3, a = family t j) a h

/-- **The six Kloosterman values modulo seven lie in two cubic families**

Write $e(t)=\exp(2\pi it/7)$, $K(a,b)=\sum_{x\ne0}e(ax+b/x)$ and $c_j=e(j)+e(-j)$.
In order of $ab=1,2,3,4,5,6$, the values are $2c_1+c_2$, $c_1+2c_3$, $2+2c_3$,
$2c_2+c_3$, $2+2c_1$, $2+2c_2$. Square parameters give the three roots of
$Y^3+3Y^2-4Y-13$, one in each of $(-3,-5/2),(-5/2,-2),(2,3)$. Nonsquares give the
roots of $Y^3-4Y^2-4Y+8$, in $(-2,-1),(1,2),(4,9/2)$. Both cubics are irreducible
and every nonzero parameter pair satisfies $|K(a,b)|<9/2<2\sqrt7$, while some have
$K(a,b)>4$. This proves the bound at seven by finite arithmetic.

Source: Emmanuel Kowalski, [Exponential sums over finite fields: elementary methods](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf#page=22),
§2.2, Definition 2.9, (2.3)–(2.4) and Remark 2.11, pp. 20–23. The two cubics and
root intervals are specializations of the defining sum. -/
public theorem two_cubic_families_of_kloosterman_values_at_seven :
    letI sevenIsPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
    let S (a b : ZMod 7) :=
      ∑ j : Fin 6,
        let x := ((j.val + 1 : ℕ) : ZMod 7)
        ZMod.stdAddChar (a * x + b * x⁻¹)
    let c (k : ℕ) := ZMod.stdAddChar (k : ZMod 7) + ZMod.stdAddChar (-(k : ZMod 7))
    let fam (t : Bool) : Fin 3 → ZMod 7 := if t then ![1, 2, 4] else ![3, 5, 6]
    let I (t : Bool) : Fin 3 → ℝ × ℝ :=
      if t then ![(-3, -5 / 2), (-5 / 2, -2), (2, 3)] else ![(-2, -1), (1, 2), (4, 9 / 2)]
    (∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 → S a b = S 1 (a * b) ∧ (S a b).im = 0 ∧ ‖S a b‖ < 9 / 2) ∧
      (∀ i : Fin 6,
          S 1 ((i.val + 1 : ℕ) : ZMod 7) =
            ![2 * c 1 + c 2, c 1 + 2 * c 3, 2 + 2 * c 3, 2 * c 2 + c 3, 2 + 2 * c 1,
                2 + 2 * c 2]
              i) ∧
        (∀ (t : Bool) (j : Fin 3),
            minpoly ℚ (S 1 (fam t j)) =
              if t then X ^ 3 + C 3 * X ^ 2 - C 4 * X - C 13
              else X ^ 3 - C 4 * X ^ 2 - C 4 * X + C 8) ∧
          (∀ (t : Bool) (j : Fin 3),
              ∃ k : Fin 3, (S 1 (fam t k)).re ∈ Set.Ioo (I t j).1 (I t j).2) ∧
            (9 / 2 : ℝ) < 2 * Real.sqrt 7 ∧ ∃ b : ZMod 7, b ≠ 0 ∧ 4 < (S 1 b).re := by
  intro S c fam I
  have one (u : F) (hu : u ≠ 0) : S 1 u = atK u := by
    change K 1 u = atK u
    simpa only [one_mul] using values 1 u one_ne_zero hu
  have ok : ∀ t j, family t j ≠ 0 := by decide +kernel
  have trans (t j) : S 1 (fam t j) = atK (family t j) := by
    cases t
    · exact one _ (ok false j)
    · exact one _ (ok true j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; have non := mul_ne_zero ha hb;
    have vk : S a b = atK (a * b) := by change K a b = _; exact values a b ha hb
    rw [vk, one _ non]
    obtain ⟨t, j, he⟩ := cover (a * b) non; rw [he]; exact ⟨rfl, atReal _, bound j⟩
  · intro i; rw [one _ (by revert i; decide +kernel), atList]
    have c1 : c 1 = ζ ^ 1 + ζ ^ 6 := congrArg₂ (· + ·) (charPow (1 : F)) (charPow (-(1 : F)))
    have c2 : c 2 = ζ ^ 2 + ζ ^ 5 := congrArg₂ (· + ·) (charPow (2 : F)) (charPow (-(2 : F)))
    have c3 : c 3 = ζ ^ 3 + ζ ^ 4 := congrArg₂ (· + ·) (charPow (3 : F)) (charPow (-(3 : F)))
    rw [c1, c2, c3]; fin_cases i <;> simp <;> ring
  · intro t j; rw [trans]; exact familyMin t j
  · intro t j; obtain ⟨k, h⟩ := brackets t j; exact ⟨k, trans t k ▸ h⟩
  · nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (7 : ℝ)), Real.sqrt_nonneg (7 : ℝ)]
  · obtain ⟨k, h⟩ := brackets false 2; exact ⟨_, ok false k, trans false k ▸ h.1⟩

end MetaMathlibExt
