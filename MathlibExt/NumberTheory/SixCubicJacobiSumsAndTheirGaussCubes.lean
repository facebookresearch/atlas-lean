/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Six cubic Jacobi sums and their Gauss cubes -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def q : Fin 6 → ℕ :=
  ![7, 13, 19, 31, 37, 43]

private def g : Fin 6 → ℕ :=
  ![3, 2, 2, 3, 2, 3]

private def J : Fin 6 → ℤ × ℤ :=
  ![(-1, -3), (-4, -3), (2, -3), (5, 6), (-4, 3), (-1, 6)]

private def mulE (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

private def chi (j : Fin 6) (x : Fin (q j)) : ℤ × ℤ :=
  if x.val = 0 then (0, 0)
  else
    let k := ((List.range (q j - 1)).find? (fun e ↦ (g j) ^ e % q j == x.val)).getD 0;
    (![(1, 0), (0, 1), (-1, -1)] (Fin.ofNat 3 k) : ℤ × ℤ)

private def conv {n : ℕ} [NeZero n] (u v : Fin n → ℤ × ℤ) (k : Fin n) : ℤ × ℤ :=
  ∑ i : Fin n, mulE (u i) (v (k - i))

private def lin {R : Type} [_inst : CommRing R] (w : R) (v : ℤ × ℤ) : R :=
  (v.1 : R) + (v.2 : R) * w

private theorem powWrap {R : Type} [CommRing R] (z : R) {q : ℕ} [NeZero q] (hz : z ^ q = 1)
    (a b : Fin q) : z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [Fin.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) q, pow_add, pow_mul, hz, one_pow, mul_one]

private theorem cycleMul {R : Type} [CommRing R] {q : ℕ} [NeZero q] (z : R) (hz : z ^ q = 1)
    (a b : Fin q → R) :
    (∑ i : Fin q, a i * z ^ i.val) * (∑ i : Fin q, b i * z ^ i.val) =
      ∑ k : Fin q, (∑ i : Fin q, a i * b (k - i)) * z ^ k.val := by
  rw [Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k i ↦ a i * b (k - i) * z ^ k.val)]; apply sum_congr rfl;
  intro i _; apply Fintype.sum_equiv (Equiv.addLeft i); intro j;
  change a i * z ^ i.val * (b j * z ^ j.val) = a i * b (i + j - i) * z ^ (i + j).val;
  rw [add_sub_cancel_left, powWrap z hz]; ring

private instance nzq (j : Fin 6) : NeZero (q j) :=
  ⟨by fin_cases j <;> decide⟩

private theorem mulLin {R : Type} [CommRing R] (w : R) (h : w ^ 2 + w + 1 = 0) (a b : ℤ × ℤ) :
    lin w (mulE a b) = lin w a * lin w b := by
  unfold lin mulE; push_cast
  linear_combination -((a.2 : R) * (b.2 : R)) * h

private def mapE {R : Type} [CommRing R] (w : R) : (ℤ × ℤ) →+ R
    where
  toFun := lin w
  map_zero' := by simp [lin]
  map_add' := by intro a b; simp [lin]; ring

private theorem transport {R : Type} [CommRing R] (w z : R) (hw : w ^ 2 + w + 1 = 0)
    (j : Fin 6) (hz : z ^ q j = 1) (a b : Fin (q j) → ℤ × ℤ) :
    (∑ i : Fin (q j), lin w (a i) * z ^ i.val) * (∑ i : Fin (q j), lin w (b i) * z ^ i.val) =
      ∑ k : Fin (q j), lin w (conv a b k) * z ^ k.val := by
  rw [cycleMul _ hz]; apply sum_congr rfl; intro k _; congr 1
  change _ = (mapE w) (∑ i : Fin (q j), mulE (a i) (b (k - i))); rw [map_sum];
  apply sum_congr rfl; intro i _; exact (mulLin w hw _ _).symm

private theorem chars :
    (∀ j,
        (range (q j - 1)).image (fun e ↦ (g j) ^ e % q j) = Icc 1 (q j - 1) ∧
          ∀ r ∈ Ico 1 (g j), ((range (q j - 1)).image (fun e ↦ r ^ e % q j)).card < q j - 1) ∧
      (∀ j : Fin 6,
          letI _inst : NeZero (q j) := ⟨by fin_cases j <;> decide⟩;
          ∀ x y : Fin (q j), chi j (x * y) = mulE (chi j x) (chi j y)) ∧
        (∀ j : Fin 6,
          letI _inst : NeZero (q j) := ⟨by fin_cases j <;> decide⟩;
          conv (chi j) (chi j) 1 = J j ∧
            (J j).1 ^ 2 - (J j).1 * (J j).2 + (J j).2 ^ 2 = (q j : ℤ) ∧
              ∀ k : Fin (q j),
                conv (conv (chi j) (chi j)) (chi j) k =
                  if k = 0 then ((q j : ℤ) - 1) • J j else -J j) :=
  by refine ⟨by decide +kernel, ?_, ?_⟩ <;> intro j <;> fin_cases j <;> decide +kernel

private theorem cube :
    ∀ (R : Type) [_inst : CommRing R] (w z : R) (j : Fin 6),
      w ^ 2 + w + 1 = 0 →
        z ^ (q j) = 1 →
          (∑ i : Fin (q j), lin w (chi j i) * z ^ i.val) ^ 3 =
            (q j : R) * lin w (J j) - lin w (J j) * (∑ i : Fin (q j), z ^ i.val) := by
  intro R _ w z j hw hz
  rw [pow_succ, pow_two, transport w z hw j hz, transport w z hw j hz];
  have H := (chars.2.2 j).2.2
  have co (k : Fin (q j)) :
    lin w (conv (conv (chi j) (chi j)) (chi j) k) * z ^ k.val =
      (if k = 0 then (q j : R) * lin w (J j) else 0) - lin w (J j) * z ^ k.val := by
    rw [H]; split_ifs with e
    · subst k; unfold lin; simp; ring
    · unfold lin; simp; ring
  simp_rw [co]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp

/-- **Six cubic Jacobi sums and their Gauss cubes**

Let $\omega^2+\omega+1=0$. For $q=7,13,19,31,37,43$ take the least positive primitive
roots $g=3,2,2,3,2,3$ and $\chi(0)=0$, $\chi(g^e)=\omega^e$. The positive Jacobi sum
$J=\sum_{x\in\mathbb F_q}\chi(x)\chi(1-x)$ has coordinates $J=u+v\omega$ equal to
$(-1,-3),(-4,-3),(2,-3),(5,6),(-4,3),(-1,6)$, respectively; $u^2-uv+v^2=q$.
For $G=\sum_{x=1}^{q-1}\chi(x)T^x$ modulo $T^q-1$, its cube has constant coefficient
$(q-1)J$ and every other coefficient is $-J$. In particular $G^3=qJ$ when
$1+T+\cdots+T^{q-1}=0$ and $T^q=1$.

Source: H. W. Lenstra Jr., [Primality testing algorithms](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1981b/art.pdf#page=8),
§2 and §6, Example (6.8) and Remark (6.9), pp. 245 and 250–251. Both sums here
use the positive convention. The six signed evaluations are derived here. -/
public theorem six_cubic_jacobi_sums_and_their_gauss_cubes :
    let q : Fin 6 → ℕ := ![7, 13, 19, 31, 37, 43]
    let g : Fin 6 → ℕ := ![3, 2, 2, 3, 2, 3]
    let J : Fin 6 → ℤ × ℤ := ![(-1, -3), (-4, -3), (2, -3), (5, 6), (-4, 3), (-1, 6)]
    let mulE (a b : ℤ × ℤ) : ℤ × ℤ :=
      (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)
    let chi (j : Fin 6) (x : Fin (q j)) : ℤ × ℤ :=
      if x.val = 0 then (0, 0)
      else
        let k := ((List.range (q j - 1)).find? (fun e ↦ (g j) ^ e % q j == x.val)).getD 0;
        (![(1, 0), (0, 1), (-1, -1)] (Fin.ofNat 3 k) : ℤ × ℤ)
    let conv {n : ℕ} [NeZero n] (u v : Fin n → ℤ × ℤ) (k : Fin n) : ℤ × ℤ :=
      ∑ i : Fin n, mulE (u i) (v (k - i))
    let lin {R : Type} [_inst : CommRing R] (w : R) (v : ℤ × ℤ) : R :=
      (v.1 : R) + (v.2 : R) * w
    ((∀ j,
          (range (q j - 1)).image (fun e ↦ (g j) ^ e % q j) = Icc 1 (q j - 1) ∧
            ∀ r ∈ Ico 1 (g j),
              ((range (q j - 1)).image (fun e ↦ r ^ e % q j)).card < q j - 1) ∧
        (∀ j : Fin 6,
            letI _inst : NeZero (q j) := ⟨by fin_cases j <;> decide⟩;
            ∀ x y : Fin (q j), chi j (x * y) = mulE (chi j x) (chi j y)) ∧
          (∀ j : Fin 6,
            letI _inst : NeZero (q j) := ⟨by fin_cases j <;> decide⟩;
            conv (chi j) (chi j) 1 = J j ∧
              (J j).1 ^ 2 - (J j).1 * (J j).2 + (J j).2 ^ 2 = (q j : ℤ) ∧
                ∀ k : Fin (q j),
                  conv (conv (chi j) (chi j)) (chi j) k =
                    if k = 0 then ((q j : ℤ) - 1) • J j else -J j)) ∧
      (∀ (R : Type) [_inst : CommRing R] (w z : R) (j : Fin 6),
        w ^ 2 + w + 1 = 0 →
          z ^ (q j) = 1 →
            (∑ i : Fin (q j), lin w (chi j i) * z ^ i.val) ^ 3 =
              (q j : R) * lin w (J j) - lin w (J j) * (∑ i : Fin (q j), z ^ i.val)) := by
  intro q g J mulE chi conv lin
  exact ⟨chars, cube⟩

end MetaMathlibExt
