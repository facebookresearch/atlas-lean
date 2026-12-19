/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Local tame conditions on a five-point subgroup of the level-eleven elliptic curve
-/
namespace CuspSymbolLattices
open WeierstrassCurve WeierstrassCurve.Affine Matrix Finset Polynomial
private abbrev I :=
  Fin 5

private abbrev J :=
  Fin 4

private abbrev W : WeierstrassCurve.Affine ℚ :=
  ⟨0, -1, 1, 0, 0⟩

private def a : J → ℚ :=
  ![0, 1, 1, 0]

private def b : J → ℚ :=
  ![0, -1, 0, -1]

private lemma on (j : J) : W.Nonsingular (a j) (b j) := by
  rw [nonsingular_iff', equation_iff']; fin_cases j <;> norm_num [W, a, b]

private def pt (j : J) : W.Point :=
  .some _ _ (on j)

private def pts : I → W.Point :=
  ![0, pt 0, pt 1, pt 2, pt 3]

private lemma plus (j : I) : pts j + pt 0 = pts (j + 1) := by
  fin_cases j <;>
    norm_num [pts, pt, Point.add_def, Point.add, slope, negY, addX, addY, negAddY, W, a,
      b]

private lemma powers (n : ℕ) : n • pt 0 = pts (Fin.ofNat 5 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ_nsmul, ih, plus]; congr 1; apply Fin.ext
    change (n % 5 + 1) % 5 = (n + 1) % 5; omega

private lemma separate : Function.Injective pts := by
  intro j k h
  fin_cases j <;> fin_cases k <;>
    first
    | rfl
    | (simp [pts, pt, a, b] at h)

private lemma support {R : Type*} [Field R] (x y : R) (eq : y ^ 2 + y = x ^ 3 - x ^ 2) :
    x * (x - 1) * y * (y - x + 1) = 0 ↔
      (x = 0 ∧ (y = 0 ∨ y = -1)) ∨ (x = 1 ∧ (y = 0 ∨ y = -1)) := by
  constructor
  · intro h
    have aux (e : x = 0 ∨ x = 1) :
      (x = 0 ∧ (y = 0 ∨ y = -1)) ∨ (x = 1 ∧ (y = 0 ∨ y = -1)) := by
      have z : x ^ 3 - x ^ 2 = 0 := by rcases e with h | h <;> rw [h] <;> ring
      have yy : y * (y + 1) = 0 := by rw [z] at eq; linear_combination eq
      have v : y = 0 ∨ y = -1 :=
        (mul_eq_zero.mp yy).imp id (fun h => by linear_combination h)
      exact e.elim (fun h => Or.inl ⟨h, v⟩) (fun h => Or.inr ⟨h, v⟩)
    apply aux; rcases mul_eq_zero.mp h with u | u
    · rcases mul_eq_zero.mp u with v | v
      · exact (mul_eq_zero.mp v).imp id sub_eq_zero.mp
      · have e : x ^ 2 * (x - 1) = 0 := by rw [v] at eq; linear_combination -eq
        exact (mul_eq_zero.mp e).imp (fun h => (by simpa using h)) sub_eq_zero.mp
    · have e : y = x - 1 := by linear_combination u
      rw [e] at eq; have h : x * (x - 1) ^ 2 = 0 := by linear_combination -eq
      exact (mul_eq_zero.mp h).imp id (fun h => sub_eq_zero.mp ((by simpa using h)))
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> ring

private def v : I → J → ℤ :=
  ![![(-2), (-2), (-3), (-3)], ![1, 0, 2, 0], ![0, 1, 0, 0], ![0, 1, 1, 2], ![1, 0, 0, 1]]

private def lead : I → J → ℤ :=
  ![![1, 1, (-1), (-1)], ![1, (-1), (-1), 1], ![1, 1, (-1), (-1)], ![1, 1, 1, 1],
    ![1, (-1), (-1), (-1)]]

private def lin : J → ℚ :=
  ![0, -1, 1, 0]

private def quad : J → ℚ :=
  ![-1, -1, 1, 1]

private def f {R : Type*} [CommRing R] (j : J) (x y : R) : R :=
  (![x, x - 1, y, y - x + 1] : J → R) j

private noncomputable def xjet (j : J) : ℚ[X] :=
  C (a j) + X

private noncomputable def yjet (j : J) (u w : ℚ) : ℚ[X] :=
  C (b j) + C u * X + C w * X ^ 2

private lemma jets (j : J) (u w : ℚ) :
    let x := xjet j
    let y := yjet j u w
    (∀ n : Fin 3, (y ^ 2 + y - x ^ 3 + x ^ 2).coeff n.val = 0) ↔ u = lin j ∧ w = quad j := by
  dsimp only
  have poly (c d : ℚ) :
    (C d + C u * X + C w * X ^ 2) ^ 2 + (C d + C u * X + C w * X ^ 2) - (C c + X) ^ 3 +
        (C c + X) ^ 2 =
      C (d ^ 2 + d - c ^ 3 + c ^ 2) + C (2 * d * u + u - 3 * c ^ 2 + 2 * c) * X +
            C (2 * d * w + u ^ 2 + w - 3 * c + 1) * X ^ 2 +
          C (2 * u * w - 1) * X ^ 3 +
        C (w ^ 2) * X ^ 4 :=
    by simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
  simp only [xjet, yjet, poly]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  fin_cases j <;> norm_num [a, b, lin, quad] <;> grind

private lemma coefficients (j h : J) :
    let g := f h (xjet j) (yjet j (lin j) (quad j))
    let n : ℕ := (v j.succ h).toNat
    (∀ k : Fin n, g.coeff k.val = 0) ∧ g.coeff n = (lead j.succ h : ℚ) := by
  have cf (j h : J) (k : ℕ) :
    (f h (xjet j) (yjet j (lin j) (quad j))).coeff k =
      (![if k = 0 then a j else if k = 1 then 1 else 0,
            if k = 0 then a j - 1 else if k = 1 then 1 else 0,
            if k = 0 then b j else if k = 1 then lin j else if k = 2 then quad j else 0,
            if k = 0 then b j - a j + 1
            else if k = 1 then lin j - 1 else if k = 2 then quad j else 0] :
          J → ℚ)
        h := by
    fin_cases h
    · change (C (a j) + X).coeff k = (if k = 0 then a j else if k = 1 then 1 else 0)
      simp only [coeff_add, coeff_C, coeff_X]
      split_ifs <;>
        first
        | (exfalso; omega)
        | ring
    · change
        (C (a j) + X - 1).coeff k = (if k = 0 then a j - 1 else if k = 1 then 1 else 0)
      simp only [coeff_sub, coeff_add, coeff_C, coeff_X, coeff_one]
      split_ifs <;>
        first
        | (exfalso; omega)
        | ring
    · change
        (C (b j) + C (lin j) * X + C (quad j) * X ^ 2).coeff k =
          (if k = 0 then b j else if k = 1 then lin j else if k = 2 then quad j else 0)
      simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
      split_ifs <;>
        first
        | (exfalso; omega)
        | ring
    · change
        (C (b j) + C (lin j) * X + C (quad j) * X ^ 2 - (C (a j) + X) + 1).coeff k =
          (if k = 0 then b j - a j + 1
          else if k = 1 then lin j - 1 else if k = 2 then quad j else 0)
      simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X,
        coeff_one]
      split_ifs <;>
        first
        | (exfalso; omega)
        | ring
  dsimp only; rw [cf]; simp only [cf]
  exact
    (by decide +kernel :
        ∀ j h : J,
          (∀ k : Fin (v j.succ h).toNat,
              (![if k.val = 0 then a j else if k.val = 1 then 1 else 0,
                      if k.val = 0 then a j - 1 else if k.val = 1 then 1 else 0,
                      if k.val = 0 then b j
                      else if k.val = 1 then lin j else if k.val = 2 then quad j else 0,
                      if k.val = 0 then b j - a j + 1
                      else
                        if k.val = 1 then lin j - 1
                        else if k.val = 2 then quad j else 0] :
                    J → ℚ)
                  h =
                0) ∧
            let k := (v j.succ h).toNat
            (![if k = 0 then a j else if k = 1 then 1 else 0,
                    if k = 0 then a j - 1 else if k = 1 then 1 else 0,
                    if k = 0 then b j
                    else if k = 1 then lin j else if k = 2 then quad j else 0,
                    if k = 0 then b j - a j + 1
                    else if k = 1 then lin j - 1 else if k = 2 then quad j else 0] :
                  J → ℚ)
                h =
              (lead j.succ h : ℚ))
      j h

private lemma infinity (c d e : ℚ) :
    let t : ℚ[X] := X
    let z := C c * t + C d * t ^ 2 + C e * t ^ 3
    (∀ n : Fin 4, (z + z ^ 2 + t ^ 2 * z + t ^ 3).coeff n.val = 0) ↔
      c = 0 ∧ d = 0 ∧ e = -1 := by
  dsimp only
  have eq :
    (C c * X + C d * X ^ 2 + C e * X ^ 3) + (C c * X + C d * X ^ 2 + C e * X ^ 3) ^ 2 +
          X ^ 2 * (C c * X + C d * X ^ 2 + C e * X ^ 3) +
        X ^ 3 =
      C c * X + C (d + c ^ 2) * X ^ 2 + C (e + 2 * c * d + c + 1) * X ^ 3 +
            C (2 * c * e + d ^ 2 + d) * X ^ 4 +
          C (2 * d * e + e) * X ^ 5 +
        C (e ^ 2) * X ^ 6 :=
    by simp only [map_add, map_mul, map_pow, map_one, map_ofNat]; ring
  rw [eq, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X]; norm_num; intro h; subst c
  norm_num; grind

private def gen (z : J → ℤ) (k : I) : ℤ :=
  ∑ j : J, v k j * z j

private lemma image (y : I → ℤ) :
    (∃ z, gen z = y) ↔ (∑ j : I, y j) = 0 ∧ (∑ j : I, (j.val : ℤ) * y j) % 5 = 0 := by
  constructor
  · rintro ⟨z, rfl⟩; simp [gen, v, Fin.sum_univ_four, Fin.sum_univ_five]
    constructor <;> omega
  · rintro ⟨sum, div⟩; simp only [Fin.sum_univ_five] at sum div; norm_num at div
    let z : J → ℤ :=
      ![(y 1 + 2 * y 2 - 2 * y 3 + 4 * y 4) / 5, y 2, (2 * y 1 - y 2 + y 3 - 2 * y 4) / 5,
        (-y 1 - 2 * y 2 + 2 * y 3 + y 4) / 5]
    refine ⟨z, ?_⟩; funext k
    fin_cases k <;> simp [gen, z, v, Fin.sum_univ_four] <;> omega

private def first : Fin 6 → J :=
  ![0, 0, 0, 1, 1, 2]

private def second : Fin 6 → J :=
  ![1, 2, 3, 2, 3, 3]

private def sign (r : I) (t : Fin 6) : ZMod 2 :=
  let a := first t
  let b := second t
  ((v r a * v r b + (if lead r a = -1 then v r b else 0) -
        (if lead r b = -1 then v r a else 0) :
      ℤ) :
    ZMod 2)

private def parity (k : Fin 6 → ZMod 2) (j : I) : ZMod 2 :=
  ∑ t : Fin 6, sign j t * k t

private def clear (k : Fin 6 → ZMod 2) : Prop :=
  k 0 = k 1 ∧ k 3 = 0 ∧ k 4 = 0 ∧ k 5 = 0

private lemma tameness : ∀ k : Fin 6 → ZMod 2, (∀ j : I, parity k j = 0) ↔ clear k := by
  unfold clear; decide +kernel

private lemma index16 :
    (univ.filter (fun k : Fin 6 → ZMod 2 => ∀ j : I, parity k j = 0)).card = 4 := by
  decide +kernel

private def dia (j : Fin 2) (t : Fin 6) : ℤ :=
  ∑ a : I,
    ∑ b : I,
      v a (first t) * v b (second t) *
        ((if a - b = Fin.ofNat 5 (j.val + 1) then (1 : ℤ) else 0) -
          (if b - a = Fin.ofNat 5 (j.val + 1) then 1 else 0))

private def matrix : Matrix (Fin 2) (Fin 6) ℤ :=
  ![![0, 5, 0, 5, (-5), (-10)], ![0, (-5), (-5), 0, (-5), (-5)]]

private lemma diaEq : dia = matrix := by
  funext j t
  fin_cases j <;> fin_cases t <;> decide +kernel

private def ab (k : Fin 6 → ℤ) : Fin 2 → ℤ :=
  matrix *ᵥ k

private lemma imDia (y : Fin 2 → ℤ) :
    (∃ k, ab k = y) ↔ (∃ k, clear (fun j => (k j : ZMod 2)) ∧ ab k = y) := by
  constructor
  · rintro ⟨k, rfl⟩; let a := k 1 + k 3 - k 4 - 2 * k 5; let b := -k 1 - k 2 - k 4 - k 5
    let z : Fin 6 → ℤ := ![a, a, -b - a, 0, 0, 0]; refine ⟨z, ?_, ?_⟩
    · simp [clear, z]
    · funext j
      fin_cases j <;>
          simp [ab, matrix, a, b, z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
        ring
  · rintro ⟨k, _, e⟩; exact ⟨k, e⟩

private lemma fiveImage (y : Fin 2 → ℤ) : (∃ k, ab k = y) ↔ ∀ j : Fin 2, 5 ∣ y j := by
  constructor
  · rintro ⟨k, rfl⟩ j
    fin_cases j <;> simp [ab, matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      omega
  · intro h; obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1
    refine ⟨![a, a, -b - a, 0, 0, 0], ?_⟩; funext j
    fin_cases j <;>
      simp [ab, matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ha, hb]
    ring

/--
**Tame signs and elliptic divisor differences at level eleven.** On $E:y^2+y=x^3-x^2$ take
$A=(0,0)$ of order five, with origin at infinity. Use the four functions $x,x-1,y,y-x+1$.
Their divisors are supported on $\langle A\rangle$; they generate an index-five sublattice of
the degree-zero divisors supported there. For each of the six exterior products $f\wedge g$,
evaluate the local sign
$$(-1)^{v(f)v(g)}\,\frac{\operatorname{lc}(f)^{v(g)}}{\operatorname{lc}(g)^{v(f)}}$$
at the five points. Write $e_{fg}$ for its integer multiplicity in a formal sum. All five
signs equal one precisely when $e_{x,x-1}\equiv e_{x,y}\pmod2$ and
$e_{x-1,y},e_{x-1,y-x+1},e_{y,y-x+1}$ are even. Thus imposing the tame signs cuts out an
index-sixteen lattice in the six exterior products.

For divisors $\sum_i a_i[iA]$ and $\sum_j b_j[jA]$ take $\sum_{i,j}a_ib_j[(i-j)A]$, imposing
$[O]=0$ and $[-Q]=-[Q]$. The image is $5\mathbf Z[A]\oplus5\mathbf Z[2A]$ both before and
after imposing the tame signs. The tame condition changes the domain but not this image. At
the affine cusps use $t=x-x_0$ and $y=y_0+ct+dt^2+O(t^3)$. At infinity put $t=-X/Y$, $z=Z/Y$
in projective coordinates. The equation $z+z^2+t^2z+t^3=0$ gives $z=-t^3+O(t^4)$, hence
$x=-t/z$ and $y=1/z$ have leading coefficients $1,-1$.

Source: Fernando Rodriguez Villegas, [Course and Project Description: Periods and special values of L-functions](https://swc-math.github.io/aws/2002/02FRVCD.pdf#page=1), Problem 1, p. 1. The project supplies the elliptic equation and asks about a non-torsion integral symbol. This finite divisor and tame-sign calculation is a derived statement, not a solution of that project problem.
-/
public theorem cusp_tame_signs_and_diamond_images_on_the_level_eleven_curve :
    let E : WeierstrassCurve.Affine ℚ := ⟨0, -1, 1, 0, 0⟩
    let a : Fin 4 → ℚ := ![0, 1, 1, 0]
    let b : Fin 4 → ℚ := ![0, -1, 0, -1]
    let f (j : Fin 4) (x y : ℚ[X]) : ℚ[X] := (![x, x - 1, y, y - x + 1] : Fin 4 → ℚ[X]) j
    ∃ (A : E.Point) (Q : Fin 5 → E.Point) (v lead : Fin 5 → Fin 4 → ℤ),
      Function.Injective Q ∧
        (∀ n : ℕ, n • A = Q (Fin.ofNat 5 n)) ∧
          Q 0 = 0 ∧
            (∀ j : Fin 4, ∃ h : E.Nonsingular (a j) (b j), Q j.succ = .some _ _ h) ∧
              (∀ x y : ℚ,
                  y ^ 2 + y = x ^ 3 - x ^ 2 →
                    (x * (x - 1) * y * (y - x + 1) = 0 ↔
                      (x = 0 ∧ (y = 0 ∨ y = -1)) ∨ (x = 1 ∧ (y = 0 ∨ y = -1)))) ∧
                (∀ j : Fin 4,
                    ∃ c d : ℚ,
                      let x := C (a j) + X
                      let y := C (b j) + C c * X + C d * X ^ 2
                      (∀ n : Fin 3, (y ^ 2 + y - x ^ 3 + x ^ 2).coeff n.val = 0) ∧
                        ∀ h : Fin 4,
                          let l := (v j.succ h).toNat
                          (∀ k : Fin l, (f h x y).coeff k.val = 0) ∧
                            (f h x y).coeff l = (lead j.succ h : ℚ)) ∧
                  (∀ c d e : ℚ,
                      let t : ℚ[X] := X
                      let z := C c * t + C d * t ^ 2 + C e * t ^ 3
                      (∀ n : Fin 4, (z + z ^ 2 + t ^ 2 * z + t ^ 3).coeff n.val = 0) ↔
                        c = 0 ∧ d = 0 ∧ e = -1) ∧
                    v 0 = ![-2, -2, -3, -3] ∧
                      lead 0 = ![1, 1, -1, -1] ∧
                        (∀ y : Fin 5 → ℤ,
                            (∃ k : Fin 4 → ℤ, ∀ r, y r = ∑ j : Fin 4, v r j * k j) ↔
                              (∑ r, y r) = 0 ∧ (∑ r : Fin 5, (r.val : ℤ) * y r) % 5 = 0) ∧
                          let first : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
                          let second : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
                          let sign (k : Fin 6 → ZMod 2) (r : Fin 5) : ZMod 2 :=
                            ∑ t : Fin 6,
                              let a := first t
                              let b := second t
                              ((v r a * v r b + (if lead r a = -1 then v r b else 0) -
                                      (if lead r b = -1 then v r a else 0) :
                                    ℤ) :
                                  ZMod 2) *
                                k t
                          let dia : Matrix (Fin 2) (Fin 6) ℤ := fun j t =>
                            ∑ a : Fin 5,
                              ∑ b : Fin 5,
                                v a (first t) * v b (second t) *
                                  ((if a - b = Fin.ofNat 5 (j.val + 1) then (1 : ℤ)
                                    else 0) -
                                    (if b - a = Fin.ofNat 5 (j.val + 1) then 1 else 0))
                          (∀ k,
                              (∀ r, sign k r = 0) ↔
                                k 0 = k 1 ∧ k 3 = 0 ∧ k 4 = 0 ∧ k 5 = 0) ∧
                            (univ.filter
                                    (fun k : Fin 6 → ZMod 2 => ∀ r, sign k r = 0)).card =
                                4 ∧
                              (∀ y : Fin 2 → ℤ, (∃ k, dia *ᵥ k = y) ↔ ∀ j, 5 ∣ y j) ∧
                                ∀ y : Fin 2 → ℤ,
                                  (∃ k,
                                      (∀ r, sign (fun j => (k j : ZMod 2)) r = 0) ∧
                                        dia *ᵥ k = y) ↔
                                    ∀ j, 5 ∣ y j := by
  intro E a b f
  refine
    ⟨pt 0, pts, v, lead, separate, powers, rfl, ?_, support, ?_, infinity, rfl, rfl, ?_,
      ?_⟩
  · intro j; refine ⟨on j, ?_⟩; fin_cases j <;> rfl
  · intro j; exact ⟨lin j, quad j, (jets j _ _).2 ⟨rfl, rfl⟩, coefficients j⟩
  · intro y; rw [← image]; constructor
    · rintro ⟨k, h⟩; exact ⟨k, (funext h).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, fun _ => rfl⟩
  · intro first second sign M; have e : M = matrix := diaEq; rw [e]
    refine ⟨tameness, index16, fiveImage, ?_⟩; intro y; rw [← fiveImage, imDia]
    exact exists_congr fun k => and_congr_left fun _ => tameness _


end CuspSymbolLattices
