/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Signed triangle relations over the real ninth cyclotomic field and reduction modulo 17 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def gen {K : Type} [_i : Field K] (b : K) : Fin 3 → QuaternionAlgebra K (-3) 0 b :=
  ![⟨0, (b ^ 2 - 1) / 3, 0, (-b ^ 2 + b + 3) / 3⟩,
    ⟨(1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩,
    ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩]

private def ord : Fin 3 → ℕ :=
  ![2, 3, 9]

private def ms {K : Type} [_i : Field K] {b : K} (u v : K)
    (q : QuaternionAlgebra K (-3) 0 b) : Matrix (Fin 2) (Fin 2) K :=
  !![q.re + u * q.imJ + 3 * v * q.imK, 3 * q.imI + 3 * v * q.imJ - 3 * u * q.imK;
    -q.imI + v * q.imJ - u * q.imK, q.re - u * q.imJ - 3 * v * q.imK]

private def roots : Fin 3 → ZMod 17 :=
  ![3, 4, 10]

private def a17 : Fin 3 → ZMod 17 :=
  ![0, 1, 0]

private def c17 : Fin 3 → ZMod 17 :=
  ![1, 1, 3]

private def mob (M : Matrix (Fin 2) (Fin 2) (ZMod 17)) (z : Option (ZMod 17)) :
    Option (ZMod 17) :=
  let w : ZMod 17 × ZMod 17 :=
    match z with
    | none => (1, 0)
    | some x => (x, 1);
  let den := M 1 0 * w.1 + M 1 1 * w.2;
  if den = 0 then none else some ((M 0 0 * w.1 + M 0 1 * w.2) * den⁻¹)

private def period (M : Matrix (Fin 2) (Fin 2) (ZMod 17)) (z : Option (ZMod 17)) : ℕ :=
  (((List.range 18).find? (fun i ↦ decide ((mob M)^[i + 1] z = z))).map (· + 1)).getD 0

private instance prime17 : Fact (Nat.Prime 17) :=
  ⟨by decide⟩

section
variable {K : Type} [Field K] [CharZero K] (b : K) (hb : b ^ 3 - 3 * b - 1 = 0)
include hb
private theorem p0_2 : (gen b 0) ^ 2 = (⟨-1, 0, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 0) 1, pow_one];
  change
    (⟨0, (b ^ 2 - 1) / 3, 0, (-b ^ 2 + b + 3) / 3⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨0, (b ^ 2 - 1) / 3, 0, (-b ^ 2 + b + 3) / 3⟩ =
      ⟨-1, 0, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((b ^ 2 - 3 * b - 2) / 3) * hb
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring

private theorem p1_2 :
    (gen b 1) ^ 2 =
      (⟨(-1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩ :
        QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 1) 1, pow_one];
  change
    (⟨(1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩ :
          QuaternionAlgebra K (-3) 0 b) *
        ⟨(1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩ =
      ⟨(-1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((b ^ 2 - 2) / 3) * hb
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring

private theorem p1_3 : (gen b 1) ^ 3 = (⟨-1, 0, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 1) 2, p1_2 b hb];
  change
    (⟨(-1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩ :
          QuaternionAlgebra K (-3) 0 b) *
        ⟨(1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩ =
      ⟨-1, 0, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((b ^ 2 - 2) / 3) * hb
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_2 :
    (gen b 2) ^ 2 =
      (⟨(b ^ 2 - 2) / 2, (b ^ 2 - 2 * b - 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 1, pow_one];
  change
    (⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨(b ^ 2 - 2) / 2, (b ^ 2 - 2 * b - 2) / 6, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((1 - b) / 3) * hb
  · dsimp only; linear_combination ((-1) / 3) * hb
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_3 :
    (gen b 2) ^ 3 = (⟨(1) / 2, (-1) / 2, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 2, p2_2 b hb];
  change
    (⟨(b ^ 2 - 2) / 2, (b ^ 2 - 2 * b - 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨(1) / 2, (-1) / 2, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((b - 1) / 6) * hb
  · dsimp only; linear_combination ((1 - b) / 6) * hb
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_4 :
    (gen b 2) ^ 4 =
      (⟨(-b ^ 2 + b + 2) / 2, (-b ^ 2 - b + 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 3, p2_3 b hb];
  change
    (⟨(1) / 2, (-1) / 2, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨(-b ^ 2 + b + 2) / 2, (-b ^ 2 - b + 2) / 6, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_5 :
    (gen b 2) ^ 5 =
      (⟨(b ^ 2 - b - 2) / 2, (-b ^ 2 - b + 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 4, p2_4 b hb];
  change
    (⟨(-b ^ 2 + b + 2) / 2, (-b ^ 2 - b + 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨(b ^ 2 - b - 2) / 2, (-b ^ 2 - b + 2) / 6, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((-b - 2) / 6) * hb
  · dsimp only; linear_combination ((b - 2) / 6) * hb
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_6 :
    (gen b 2) ^ 6 = (⟨(-1) / 2, (-1) / 2, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 5, p2_5 b hb];
  change
    (⟨(b ^ 2 - b - 2) / 2, (-b ^ 2 - b + 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨(-1) / 2, (-1) / 2, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((1 - b) / 6) * hb
  · dsimp only; linear_combination ((1 - b) / 6) * hb
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_7 :
    (gen b 2) ^ 7 =
      (⟨(2 - b ^ 2) / 2, (b ^ 2 - 2 * b - 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 6, p2_6 b hb];
  change
    (⟨(-1) / 2, (-1) / 2, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨(2 - b ^ 2) / 2, (b ^ 2 - 2 * b - 2) / 6, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_8 :
    (gen b 2) ^ 8 =
      (⟨(-b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 7, p2_7 b hb];
  change
    (⟨(2 - b ^ 2) / 2, (b ^ 2 - 2 * b - 2) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨(-b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((b - 4) / 6) * hb
  · dsimp only; linear_combination ((b) / 6) * hb
  · dsimp only; ring
  · dsimp only; ring

private theorem p2_9 : (gen b 2) ^ 9 = (⟨-1, 0, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  rw [pow_succ (gen b 2) 8, p2_8 b hb];
  change
    (⟨(-b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨-1, 0, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((1 - b) / 3) * hb
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring

private theorem prod01 :
    gen b 0 * gen b 1 =
      (⟨(b) / 2, (2 * b ^ 2 - b - 4) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) := by
  change
    (⟨0, (b ^ 2 - 1) / 3, 0, (-b ^ 2 + b + 3) / 3⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩ =
      _
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((b ^ 2 - b + 1) / 6) * hb
  · dsimp only; linear_combination ((b ^ 2 - b - 3) / 6) * hb
  · dsimp only; linear_combination ((b + 2) / 6) * hb
  · dsimp only; linear_combination ((-b) / 6) * hb

private theorem productOne : gen b 0 * gen b 1 * gen b 2 = 1 := by
  rw [prod01 b hb];
  change
    (⟨(b) / 2, (2 * b ^ 2 - b - 4) / 6, 0, 0⟩ : QuaternionAlgebra K (-3) 0 b) *
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩ =
      ⟨1, 0, 0, 0⟩
  rw [QuaternionAlgebra.mk_mul_mk]; apply QuaternionAlgebra.ext
  · dsimp only; linear_combination ((b - 1) / 3) * hb
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only; ring

private theorem first0 (n : Fin 2) (hn : n.val ≠ 0) : ((gen b 0) ^ n.val).imI ≠ 0 := by
  fin_cases n
  · exact False.elim (hn rfl)
  · rw [pow_one]; change ((b ^ 2 - 1) / 3 : K) ≠ 0; intro e; apply (one_ne_zero (α := K));
    linear_combination (2 * b ^ 2 - b - 4) * e + ((1 - 2 * b) / 3) * hb

private theorem first1 (n : Fin 3) (hn : n.val ≠ 0) : ((gen b 1) ^ n.val).imI ≠ 0 := by
  fin_cases n
  · exact False.elim (hn rfl)
  · rw [pow_one]; change ((-2 * b - 1) / 6 : K) ≠ 0; intro e; apply (one_ne_zero (α := K));
    linear_combination (8 * b ^ 2 - 4 * b - 22) * e + ((8) / 3) * hb
  · rw [p1_2 b hb]; change ((-2 * b - 1) / 6 : K) ≠ 0; intro e; apply (one_ne_zero (α := K));
    linear_combination (8 * b ^ 2 - 4 * b - 22) * e + ((8) / 3) * hb

private theorem first2 (n : Fin 9) (hn : n.val ≠ 0) : ((gen b 2) ^ n.val).imI ≠ 0 := by
  fin_cases n
  · exact False.elim (hn rfl)
  · rw [pow_one]; change ((-2 * b ^ 2 + b + 4) / 6 : K) ≠ 0; intro e;
    apply (one_ne_zero (α := K));
    linear_combination (2 - 2 * b ^ 2) * e + ((1 - 2 * b) / 3) * hb
  · rw [p2_2 b hb]; change ((b ^ 2 - 2 * b - 2) / 6 : K) ≠ 0; intro e;
    apply (one_ne_zero (α := K));
    linear_combination (2 * b ^ 2 - 2 * b - 6) * e + ((3 - b) / 3) * hb
  · rw [p2_3 b hb]; change ((-1) / 2 : K) ≠ 0; intro e; apply (one_ne_zero (α := K));
    linear_combination (-2) * e + (0) * hb
  · rw [p2_4 b hb]; change ((-b ^ 2 - b + 2) / 6 : K) ≠ 0; intro e;
    apply (one_ne_zero (α := K)); linear_combination (2 - 2 * b) * e + ((-1) / 3) * hb
  · rw [p2_5 b hb]; change ((-b ^ 2 - b + 2) / 6 : K) ≠ 0; intro e;
    apply (one_ne_zero (α := K)); linear_combination (2 - 2 * b) * e + ((-1) / 3) * hb
  · rw [p2_6 b hb]; change ((-1) / 2 : K) ≠ 0; intro e; apply (one_ne_zero (α := K));
    linear_combination (-2) * e + (0) * hb
  · rw [p2_7 b hb]; change ((b ^ 2 - 2 * b - 2) / 6 : K) ≠ 0; intro e;
    apply (one_ne_zero (α := K));
    linear_combination (2 * b ^ 2 - 2 * b - 6) * e + ((3 - b) / 3) * hb
  · rw [p2_8 b hb]; change ((-2 * b ^ 2 + b + 4) / 6 : K) ≠ 0; intro e;
    apply (one_ne_zero (α := K));
    linear_combination (2 - 2 * b ^ 2) * e + ((1 - 2 * b) / 3) * hb

end
private theorem matrixProduct {K : Type} [Field K] (b u v : K) (hu : u ^ 2 + 3 * v ^ 2 = b)
    (q t : QuaternionAlgebra K (-3) 0 b) : ms u v (q * t) = ms u v q * ms u v t := by
  subst b
  rcases q with ⟨q0, q1, q2, q3⟩; rcases t with ⟨t0, t1, t2, t3⟩;
  rw [QuaternionAlgebra.mk_mul_mk]; ext i j;
  fin_cases i <;> fin_cases j <;> simp [ms, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private def mt (r i : Fin 3) :=
  ms (a17 r) (c17 r) (gen (roots r) i)

private theorem cycleCounts :
    (∀ b : ZMod 17, b ^ 3 - 3 * b - 1 = 0 ↔ b = 3 ∨ b = 4 ∨ b = 10) ∧
      ∀ r : Fin 3,
        (a17 r) ^ 2 + 3 * (c17 r) ^ 2 = roots r ∧
          ∀ i : Fin 3,
            (mt r i).det = 1 ∧
              Function.Bijective (mob (mt r i)) ∧
                ∀ d : Fin 19,
                  (univ.filter (fun z : Option (ZMod 17) ↦ period (mt r i) z = d.val)).card =
                    (if i = 0 then (if d.val = 1 then 2 else if d.val = 2 then 16 else 0)
                    else
                      if i = 1 then (if d.val = 3 then 18 else 0)
                      else (if d.val = 9 then 18 else 0)) :=
  by unfold Function.Bijective Function.Injective Function.Surjective; decide +kernel

/-- **Signed triangle relations over the real ninth cyclotomic field and reduction modulo 17**

Let $b^3-3b-1=0$, $\alpha^2=-3$, $\beta^2=b$, and $\beta\alpha=-\alpha\beta$.
In the basis $1,\alpha,\beta,\alpha\beta$ the three generators have coordinates
$s_2=(0,(b^2-1)/3,0,(-b^2+b+3)/3)$, $s_3=(1/2,(-2b-1)/6,(3-b^2)/2,(1-b^2)/6)$,
and $s_9=(b/2,(-2b^2+b+4)/6,0,0)$. In characteristic zero their first positive
scalar powers are $s_2^2=s_3^3=s_9^9=-1$, while $s_2s_3s_9=1$.

Modulo $17$ the roots are $3,4,10$. Take $(u,v)=(0,1),(1,1),(0,3)$ respectively,
and send $\alpha$ to $\begin{pmatrix}0&3\\-1&0\end{pmatrix}$ and $\beta$ to
$\begin{pmatrix}u&3v\\v&-u\end{pmatrix}$. At all three roots the resulting matrices
have determinant one. On the eighteen projective points $s_2$ fixes two and exchanges
eight pairs, $s_3$ has six cycles of length three, and $s_9$ has two of length nine.

Source: John Voight, [Shimura curve computations](https://jvoight.github.io/articles/shimura-clay-proceedings-071707.pdf#page=8),
§5.4, pp. 8–9, on the real ninth cyclotomic field and its triangle group. The signs,
first scalar powers and three finite specializations are derived here. -/
public theorem signed_triangle_relations_over_the_real_ninth_cyclotomic_field_at_seventeen :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let gen {K : Type} [_i : Field K] (b : K) : Fin 3 → QuaternionAlgebra K (-3) 0 b :=
      ![⟨0, (b ^ 2 - 1) / 3, 0, (-b ^ 2 + b + 3) / 3⟩,
        ⟨(1) / 2, (-2 * b - 1) / 6, (3 - b ^ 2) / 2, (1 - b ^ 2) / 6⟩,
        ⟨(b) / 2, (-2 * b ^ 2 + b + 4) / 6, 0, 0⟩]
    let ord : Fin 3 → ℕ := ![2, 3, 9]
    let ms {K : Type} [_i : Field K] {b : K} (u v : K) (q : QuaternionAlgebra K (-3) 0 b) :
      Matrix (Fin 2) (Fin 2) K :=
      !![q.re + u * q.imJ + 3 * v * q.imK, 3 * q.imI + 3 * v * q.imJ - 3 * u * q.imK;
        -q.imI + v * q.imJ - u * q.imK, q.re - u * q.imJ - 3 * v * q.imK]
    let roots : Fin 3 → ZMod 17 := ![3, 4, 10]
    let a17 : Fin 3 → ZMod 17 := ![0, 1, 0]
    let c17 : Fin 3 → ZMod 17 := ![1, 1, 3]
    let mob (M : Matrix (Fin 2) (Fin 2) (ZMod 17)) (z : Option (ZMod 17)) :
      Option (ZMod 17) :=
      let w : ZMod 17 × ZMod 17 :=
        match z with
        | none => (1, 0)
        | some x => (x, 1);
      let den := M 1 0 * w.1 + M 1 1 * w.2;
      if den = 0 then none else some ((M 0 0 * w.1 + M 0 1 * w.2) * den⁻¹)
    let period (M : Matrix (Fin 2) (Fin 2) (ZMod 17)) (z : Option (ZMod 17)) : ℕ :=
      (((List.range 18).find? (fun i ↦ decide ((mob M)^[i + 1] z = z))).map (· + 1)).getD 0
    (∀ (K : Type) [_i : Field K] [_h : CharZero K] (b : K),
        b ^ 3 - 3 * b - 1 = 0 →
          gen b 0 * gen b 1 * gen b 2 = 1 ∧
            ∀ i : Fin 3,
              (gen b i) ^ (ord i) = -1 ∧
                ∀ n : Fin (ord i), n.val ≠ 0 → ((gen b i) ^ n.val).imI ≠ 0) ∧
      (∀ (K : Type) [_i : Field K] (b u v : K),
          u ^ 2 + 3 * v ^ 2 = b →
            ∀ q t : QuaternionAlgebra K (-3) 0 b, ms u v (q * t) = ms u v q * ms u v t) ∧
        (∀ b : ZMod 17, b ^ 3 - 3 * b - 1 = 0 ↔ b = 3 ∨ b = 4 ∨ b = 10) ∧
          ∀ r : Fin 3,
            (a17 r) ^ 2 + 3 * (c17 r) ^ 2 = roots r ∧
              ∀ i : Fin 3,
                let M := ms (a17 r) (c17 r) (gen (roots r) i);
                M.det = 1 ∧
                  Function.Bijective (mob M) ∧
                    ∀ d : Fin 19,
                      (univ.filter (fun z : Option (ZMod 17) ↦ period M z = d.val)).card =
                        (if i = 0 then (if d.val = 1 then 2 else if d.val = 2 then 16 else 0)
                        else
                          if i = 1 then (if d.val = 3 then 18 else 0)
                          else (if d.val = 9 then 18 else 0)) := by
  intro gen ord ms roots a17 c17 mob period
  refine ⟨?_, fun _ _ ↦ matrixProduct, cycleCounts⟩; intro K _ _ b hb;
  refine ⟨productOne b hb, ?_⟩; intro i; fin_cases i
  · refine ⟨?_, first0 b hb⟩; change (MetaMathlibExt.gen b 0) ^ 2 = -1; rw [p0_2 b hb];
    apply QuaternionAlgebra.ext <;> simp
  · refine ⟨?_, first1 b hb⟩; change (MetaMathlibExt.gen b 1) ^ 3 = -1; rw [p1_3 b hb];
    apply QuaternionAlgebra.ext <;> simp
  · refine ⟨?_, first2 b hb⟩; change (MetaMathlibExt.gen b 2) ^ 9 = -1; rw [p2_9 b hb];
    apply QuaternionAlgebra.ext <;> simp

end MetaMathlibExt
