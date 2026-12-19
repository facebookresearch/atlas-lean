/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EllipticCurve.TateNormalForm
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib

/-! # Torsion loci in an elliptic normal form -/

namespace MetaMathlibExt

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Finset

private abbrev W {K : Type*} [Field K] (a v : K) :=
  tateNormalForm (-v) (1 - a)

private theorem orders {K : Type*} [Field K] [DecidableEq K] (a v : K) (hv : v ≠ 0)
    (hd : (W a v).Δ ≠ 0) :
    ∃ (h : (W a v).toAffine.Nonsingular 0 0) (h2 :
      (W a v).toAffine.Nonsingular (-v) ((a - 1) * v)) (h3 :
      (W a v).toAffine.Nonsingular (1 - a) (a - 1 - v)),
      let P := Point.some 0 0 h
      2 • P = Point.some _ _ h2 ∧
        3 • P = Point.some _ _ h3 ∧
          (addOrderOf P = 4 ↔ a = 1) ∧
            (addOrderOf P = 5 ↔ a = 1 + v) ∧ (addOrderOf P = 6 ↔ (a - 1) * (a - 2) + v = 0) := by
  let E := (W a v).toAffine
  have fs : E.a₁ = a ∧ E.a₂ = v ∧ E.a₃ = v ∧ E.a₄ = 0 ∧ E.a₆ = 0 := by
    simp [E, tateNormalForm]
  rcases fs with ⟨A, B, C, D, F⟩
  have eq (x y : K) : E.Equation x y ↔ y ^ 2 + a * x * y + v * y = x ^ 3 + v * x ^ 2 := by
    rw [equation_iff]; simp [A, B, C, D, F]
  have h : E.Nonsingular 0 0 :=
    (E.equation_iff_nonsingular_of_Δ_ne_zero hd).mp ((eq 0 0).mpr (by ring))
  have h2 : E.Nonsingular (-v) ((a - 1) * v) :=
    (E.equation_iff_nonsingular_of_Δ_ne_zero hd).mp ((eq _ _).mpr (by ring))
  have h3 : E.Nonsingular (1 - a) (a - 1 - v) :=
    (E.equation_iff_nonsingular_of_Δ_ne_zero hd).mp ((eq _ _).mpr (by ring))
  let P := Point.some _ _ h; let Q := Point.some _ _ h2; let T := Point.some _ _ h3
  have hy : (0 : K) ≠ E.negY 0 0 := by simp [negY, C, hv]
  have sx : E.slope 0 0 0 0 = 0 := by rw [slope_of_Y_ne rfl hy]; simp [A, B, C, D]
  have two : 2 • P = Q := by
    rw [two_nsmul]; change Point.some _ _ h + Point.some _ _ h = Point.some _ _ h2
    rw [add_self_of_Y_ne hy, Point.some.injEq]; simp [sx, addY, negY, negAddY, addX, A, B, C];
    ring
  have sl : E.slope (-v) 0 ((a - 1) * v) 0 = 1 - a := by
    rw [slope_of_X_ne (neg_ne_zero.mpr hv)]; field_simp [hv]; ring
  have three : 3 • P = T := by
    rw [show 3 = 2 + 1 by decide, add_nsmul, two, one_nsmul];
    change Point.some _ _ h2 + Point.some _ _ h = Point.some _ _ h3
    rw [add_of_X_ne (neg_ne_zero.mpr hv), Point.some.injEq];
    simp [sl, addY, negY, negAddY, addX, A, B, C]; constructor <;> ring
  have non (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) : j • P ≠ 0 := by
    rcases hj with rfl | rfl | rfl
    · simpa only [one_nsmul] using some_ne_zero h
    · rw [two]; exact some_ne_zero h2
    · rw [three]; exact some_ne_zero h3
  have ex (n : ℕ) (hn : n = 4 ∨ n = 5 ∨ n = 6) : addOrderOf P = n ↔ n • P = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero]; constructor
    · intro e; rw [e]
    · intro d; let j := addOrderOf P
      have dp : j ∣ n := d
      have hp : j ≠ 0 := by intro e; rw [e, zero_dvd_iff] at dp; omega
      have le := Nat.le_of_dvd (by omega : 0 < n) dp
      have low : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 := by
        have N : j • P = 0 := addOrderOf_nsmul_eq_zero P
        exact
          ⟨fun e ↦ non _ (Or.inl e) N, fun e ↦ non _ (Or.inr (Or.inl e)) N, fun e ↦
            non _ (Or.inr (Or.inr e)) N⟩
      change j = n; rcases hn with rfl | rfl | rfl <;> interval_cases j <;> norm_num at *
  refine ⟨h, h2, h3, two, three, ?_, ?_, ?_⟩
  · rw [ex 4 (by decide), show 4 = 2 + 2 by decide, add_nsmul, two, add_eq_zero_iff_eq_neg]
    change Point.some _ _ h2 = -Point.some _ _ h2 ↔ _
    rw [neg_some, Point.some.injEq]
    simp only [negY, A, C, mul_neg, sub_neg_eq_add, true_and]; constructor <;> intro H
    · apply (mul_left_inj' hv).mp; linear_combination H
    · rw [H]; ring
  · rw [ex 5 (by decide), show 5 = 3 + 2 by decide, add_nsmul, three, two,
      add_eq_zero_iff_eq_neg]
    change Point.some _ _ h3 = -Point.some _ _ h2 ↔ _
    rw [neg_some, Point.some.injEq]
    simp only [negY, A, C, mul_neg, sub_neg_eq_add]; constructor
    · rintro ⟨H, _⟩; linear_combination -H
    · intro H; rw [H]; constructor <;> ring
  · rw [ex 6 (by decide), show 6 = 3 + 3 by decide, add_nsmul, three, add_eq_zero_iff_eq_neg]
    change Point.some _ _ h3 = -Point.some _ _ h3 ↔ _
    rw [neg_some, Point.some.injEq]
    simp only [negY,A,C,neg_sub,true_and];
    constructor <;> intro H <;> linear_combination -H

private theorem discs {K : Type*} [Field K] (v c : K) :
    (W 1 v).Δ = v ^ 4 * (1 - 16 * v) ∧
      (W (1 + v) v).Δ = v ^ 5 * (1 - 11 * v - v ^ 2) ∧
        (W (1 - c) (-c * (1 + c))).Δ = c ^ 6 * (1 + c) ^ 3 * (1 + 9 * c) := by
  simp only [W, tateNormalForm_Δ]; constructor; · ring
  constructor <;> ring

private theorem sizes (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) :
    let K := ZMod p
    let g (n : ℕ) :=
      (univ.filter fun t : K ↦
          if n = 4 then (W 1 t).Δ ≠ 0
          else if n = 5 then (W (1 + t) t).Δ ≠ 0 else (W (1 - t) (-t * (1 + t))).Δ ≠ 0).card
    (g 4 : ℤ) = p - 2 ∧ (g 5 : ℤ) = p - 2 - quadraticChar (ZMod p) 5 ∧ (g 6 : ℤ) = p - 3 := by
  intro K g
  have nz (n : ℕ) (hn : 0 < n) (h : n < p) : (n : K) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hn h)
  have n2 : (2 : K) ≠ 0 := nz 2 (by decide) (by omega)
  have n3 : (3 : K) ≠ 0 := nz 3 (by decide) (by omega)
  have n5 : (5 : K) ≠ 0 := nz 5 (by decide) (by omega)
  have n16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ n2
  have n9 : (9 : K) ≠ 0 := by rw [show (9 : K) = 3 ^ 2 by norm_num]; exact pow_ne_zero _ n3
  have n8 : (8 : K) ≠ 0 := by rw [show (8 : K) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ n2
  have sum (h : K → Prop) [DecidablePred h] :
    (univ.filter h).card + (univ.filter fun x ↦ ¬h x).card = p := by
    simpa [K] using (card_filter_add_card_filter_not (s := univ) h)
  have c4 : (univ.filter fun t : K ↦ (W 1 t).Δ = 0) = {0, 16⁻¹} := by
    ext t;
    simp only [mem_filter, mem_univ, true_and, (discs t t).1, mul_eq_zero,
      pow_eq_zero_iff (by decide : 4 ≠ 0), mem_insert, mem_singleton]
    apply or_congr_right;
    constructor <;> intro e <;> field_simp [n16] at * <;> linear_combination -e
  have c6 :
    (univ.filter fun t : K ↦ (W (1 - t) (-t * (1 + t))).Δ = 0) = {0, -1, -(9 : K)⁻¹} := by
    ext t;
    simp only [mem_filter, mem_univ, true_and, (discs t t).2.2, mul_eq_zero,
      pow_eq_zero_iff (by decide : 6 ≠ 0), pow_eq_zero_iff (by decide : 3 ≠ 0), mem_insert,
      mem_singleton, or_assoc]
    have A : 1 + t = 0 ↔ t = -1 := by constructor <;> intro h <;> linear_combination h
    have B : 1 + 9 * t = 0 ↔ t = -(9 : K)⁻¹ := by
      constructor <;> intro h <;> field_simp [n9] at * <;> linear_combination h
    rw [A, B]
  let R := univ.filter fun t : K ↦ 1 - 11 * t - t ^ 2 = 0
  have c5 : (univ.filter fun t : K ↦ (W (1 + t) t).Δ = 0) = insert 0 R := by
    ext t
    simp [R, (discs t t).2.1]
  have zb : (0 : K) ∉ R := by simp [R]
  let Y := univ.filter fun y : K ↦ y ^ 2 = 5
  have bij : R.card = Y.card := by
    apply Finset.card_bij (fun t _ ↦ (2 * t + 11) / 5)
    · intro t ht; have h := (mem_filter.mp ht).2; apply mem_filter.mpr;
      refine ⟨mem_univ _, ?_⟩
      field_simp [n5]; linear_combination -4 * h
    · intro i _ j _ h; field_simp [n5] at h;
      exact (mul_left_cancel₀ n2) (by linear_combination h)
    · intro y hy; have h := (mem_filter.mp hy).2
      refine ⟨(5 * y - 11) / 2, ?_, ?_⟩
      · apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩; field_simp [n2];
        linear_combination -25 * h
      · field_simp [n2, n5]; ring
  have cy : (Y.card : ℤ) = quadraticChar (ZMod p) 5 + 1 := by
    have h := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) 5
    have eq : Y = {x : ZMod p | x ^ 2 = 5}.toFinset := by ext x; simp [Y]
    rw [eq]; exact h
  have d46 : (-1 : K) ≠ -(9 : K)⁻¹ := by
    intro e; field_simp [n9] at e; apply n8
    linear_combination -e
  have a4 := sum fun t ↦ (W 1 t).Δ = 0; have a5 := sum fun t ↦ (W (1 + t) t).Δ = 0
  have a6 := sum fun t ↦ (W (1 - t) (-t * (1 + t))).Δ = 0
  rw [c4] at a4; rw [c6] at a6; rw [c5, card_insert_of_notMem zb, bij] at a5
  have dm : (0 : K) ≠ (16 : K)⁻¹ := (inv_ne_zero n16).symm
  have dn : (0 : K) ≠ -(9 : K)⁻¹ := (neg_ne_zero.mpr (inv_ne_zero n9)).symm
  have one : (0 : K) ≠ -1 := by simp
  rw [card_pair dm] at a4
  rw [card_insert_of_notMem (by simp [one, dn]), card_pair d46] at a6
  have E4 : g 4 = (univ.filter fun x : K ↦ ¬(W 1 x).Δ = 0).card := by
    apply congrArg Finset.card; ext x; simp
  have E5 : g 5 = (univ.filter fun x : K ↦ ¬(W (1 + x) x).Δ = 0).card := by
    apply congrArg Finset.card; ext x; norm_num [g]
  have E6 : g 6 = (univ.filter fun x : K ↦ ¬(W (1 - x) (-x * (1 + x))).Δ = 0).card := by
    apply congrArg Finset.card; ext x; norm_num [g]
  rw [← E4] at a4; rw [← E5] at a5; rw [← E6] at a6
  omega

open Classical in
/-- **Exact torsion orders four, five and six in an elliptic normal form**

On $y^2+axy+vy=x^3+vx^2$ take $P=(0,0)$ and assume $v\ne0$ and smoothness.
Then $2P=(-v,(a-1)v)$ and $3P=(1-a,a-1-v)$. The loci of orders four, five and six
are $a=1$, $a=1+v$ and $v=-(a-1)(a-2)$, respectively. Over a prime field of order $p\ge7$
they contain $p-2$, $p-2-(5/p)$ and $p-3$ smooth parameters; these are not counts of
unpointed curves. The discriminants are specializations of the Tate normal-form invariant.

Source: Kevin Buzzard, [Explicit models for modular curves](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/explicit_models_for_modular_curves.pdf#page=3),
pp. 2–3. The order-six criterion and the three parameter counts follow from the multiples
and the discriminant. -/
public theorem origin_torsion_loci_four_five_six {K : Type*} [Field K] [DecidableEq K]
    (a v : K) (hv : v ≠ 0) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) :
    let E := (WeierstrassCurve.tateNormalForm (-v) (1 - a)).toAffine
    (E.Δ ≠ 0 →
        ∃ (h : E.Nonsingular 0 0) (h2 : E.Nonsingular (-v) ((a - 1) * v)) (h3 :
          E.Nonsingular (1 - a) (a - 1 - v)),
          let P := Point.some _ _ h
          2 • P = Point.some _ _ h2 ∧
            3 • P = Point.some _ _ h3 ∧
              (addOrderOf P = 4 ↔ a = 1) ∧
                (addOrderOf P = 5 ↔ a = 1 + v) ∧
                  (addOrderOf P = 6 ↔ (a - 1) * (a - 2) + v = 0)) ∧
      (let D (a v : ZMod p) := (WeierstrassCurve.tateNormalForm (-v) (1 - a)).Δ;
        ((univ.filter fun t ↦ D 1 t ≠ 0).card : ℤ) = p - 2 ∧
          ((univ.filter fun t ↦ D (1 + t) t ≠ 0).card : ℤ) =
              p - 2 - quadraticChar (ZMod p) 5 ∧
            ((univ.filter fun t ↦ D (1 - t) (-t * (1 + t)) ≠ 0).card : ℤ) = p - 3) ∧
        ∀ c : K,
          (WeierstrassCurve.tateNormalForm (-v) (1 - 1 : K)).Δ = v ^ 4 * (1 - 16 * v) ∧
            (WeierstrassCurve.tateNormalForm (-v) (1 - (1 + v))).Δ =
                v ^ 5 * (1 - 11 * v - v ^ 2) ∧
              (WeierstrassCurve.tateNormalForm (-(-c * (1 + c))) (1 - (1 - c))).Δ =
                c ^ 6 * (1 + c) ^ 3 * (1 + 9 * c) :=
  by intro E; exact ⟨orders a v hv, sizes p hp, discs v⟩

end MetaMathlibExt
