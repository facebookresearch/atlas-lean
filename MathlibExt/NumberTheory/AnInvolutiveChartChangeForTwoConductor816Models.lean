/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Two weighted models of a genus-two curve -/

namespace MetaMathlibExt
open Finset
private def A {R : Type*} [CommRing R] (x z y : R) :=
  y ^ 2 + (2 * x ^ 3 - 4 * x ^ 2 * z - x * z ^ 2 + z ^ 3) * y + x ^ 6

private def B {R : Type*} [CommRing R] (x z y : R) :=
  y ^ 2 + (2 * x ^ 3 + z * (3 * x + z) * (4 * x + z)) * y + x ^ 6

private def T {R : Type*} [CommRing R] (P : R × R × R) : R × R × R :=
  (-P.1, 2 * P.1 + P.2.1, P.2.2)

private def scale {R : Type*} [CommRing R] (l : R) (P : R × R × R) : R × R × R :=
  (l * P.1, l * P.2.1, l ^ 3 * P.2.2)

private theorem ident {R : Type*} [CommRing R] (x z y : R) : B (-x) (2 * x + z) y = A x z y :=
  by unfold A B; ring

private theorem symmT {R : Type*} [CommRing R] (P : R × R × R) : T (T P) = P := by
  rcases P with ⟨x, z, y⟩; unfold T; simp

private theorem scaledT {R : Type*} [CommRing R] (l : R) (P : R × R × R) :
    T (scale l P) = scale l (T P) := by rcases P with ⟨x, z, y⟩; unfold scale T; simp; ring

private theorem infinity {K : Type*} [Field K] (u : K) : A 1 0 u = 0 ↔ u = -1 := by
  have e : A 1 0 u = (u + 1) ^ 2 := by unfold A; ring
  rw [e, pow_eq_zero_iff (by decide : 2 ≠ 0)];
  constructor <;> intro h <;> linear_combination h

private theorem pole {K : Type*} [Field K] (h : (2 : K) ≠ 0) (u : K) :
    A (-(1 / 2)) 1 u = 0 ↔ u = -(1 / 8) := by
  have e : A (-(1 / 2)) 1 u = (u + 1 / (2 : K) ^ 3) ^ 2 := by unfold A; field_simp; ring
  rw [e, pow_eq_zero_iff (by decide : 2 ≠ 0)]; norm_num1;
  constructor <;> intro ha <;> linear_combination ha

/-- **An involutive chart change for two conductor-816 models**

In weighted coordinates $(X,Z,Y)$ of weights $(1,1,3)$ the equations are
$Y^2+hY+X^6=0$, with $h_A=2X^3-4X^2Z-XZ^2+Z^3$ and $h_B=2X^3+Z(3X+Z)(4X+Z)$.
The involution $T(X,Z,Y)=(-X,2X+Z,Y)$ interchanges the equations and respects scaling.
For $Z=1$ and $2x+1\ne0$, the affine coordinates become $-x/(2x+1),y/(2x+1)^3$.
When $2\ne0$, the point $(-1/2,-1/8)$ is interchanged with $[1:0:-1]$ at infinity.
In characteristic two the map is the identity. At $2,3,5,7,11,13,17,19,23,29,31,37,41,43$
the two equations each have $4,5,6,10,14,14,23,16,26,22,30,46,38,40$ points including
infinity. These are counts of the equations, also at bad primes. The conductor identifies
the source models; it is not computed here.

Source: Tim Dokchitser, Rob de Jeu and Don Zagier, [Numerical verification of Beilinson’s conjecture for K₂ of hyperelliptic curves](https://arxiv.org/pdf/math/0405040#page=31),
Examples 10.5 and 10.8, pp. 29–30, and Remark 10.12, p. 31. -/
public theorem an_involutive_chart_change_for_two_conductor816_models (K : Type*) [Field K] :
    let A (x z y : K) := y ^ 2 + (2 * x ^ 3 - 4 * x ^ 2 * z - x * z ^ 2 + z ^ 3) * y + x ^ 6
    let B (x z y : K) := y ^ 2 + (2 * x ^ 3 + z * (3 * x + z) * (4 * x + z)) * y + x ^ 6
    let T (p : K × K × K) := (-p.1, 2 * p.1 + p.2.1, p.2.2)
    let S (l : K) (p : K × K × K) := (l * p.1, l * p.2.1, l ^ 3 * p.2.2)
    (∀ x z y, B (-x) (2 * x + z) y = A x z y) ∧
      (∀ p, T (T p) = p) ∧
        (∀ l p, T (S l p) = S l (T p)) ∧
          (∀ u, A 1 0 u = 0 ↔ u = -1) ∧
            ((2 : K) ≠ 0 →
                (∀ u, A (-(1 / 2)) 1 u = 0 ↔ u = -(1 / 8)) ∧
                  S (1 / 2) (T (1, 0, -1)) = (-(1 / 2), 1, -(1 / 8))) ∧
              (∀ x y : K,
                  2 * x + 1 ≠ 0 →
                    S (1 / (2 * x + 1)) (T (x, 1, y)) =
                      (-x / (2 * x + 1), 1, y / (2 * x + 1) ^ 3)) ∧
                ((2 : K) = 0 → ∀ p, T p = p) ∧
                  (∀ i : Fin 14,
                    let p : ℕ := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] i
                    letI : NeZero p :=
                      ⟨(by decide +kernel :
                            ∀ k : Fin 14,
                              (![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] k : ℕ) ≠
                                0)
                          i⟩
                    let a (x y : ZMod p) :=
                      y ^ 2 + (2 * x ^ 3 - 4 * x ^ 2 - x + 1) * y + x ^ 6
                    let b (x y : ZMod p) :=
                      y ^ 2 + (2 * x ^ 3 + (3 * x + 1) * (4 * x + 1)) * y + x ^ 6
                    let n : ℕ := ![4, 5, 6, 10, 14, 14, 23, 16, 26, 22, 30, 46, 38, 40] i
                    1 + (univ.filter (fun q : ZMod p × ZMod p ↦ a q.1 q.2 = 0)).card = n ∧
                      1 + (univ.filter (fun q : ZMod p × ZMod p ↦ b q.1 q.2 = 0)).card = n) := by
  intro a b t s; refine ⟨ident, symmT, scaledT, infinity, ?_, ?_, ?_, ?_⟩
  · intro h; refine ⟨pole h, ?_⟩
    have hn : (8 : K) ≠ 0 := by convert pow_ne_zero 3 h using 1; norm_num
    dsimp [s, t]; ext <;> field_simp [hn] <;> ring
  · intro x y h; dsimp [s, t]; ext <;> field_simp
  · intro h p; rcases p with ⟨x, z, y⟩; have t2 : x + x = 0 := by rw [← two_mul, h, zero_mul]
    dsimp [t]; rw [h, zero_mul, zero_add, neg_eq_iff_add_eq_zero.mpr t2]
  · intro i; fin_cases i <;> decide +kernel

end MetaMathlibExt
