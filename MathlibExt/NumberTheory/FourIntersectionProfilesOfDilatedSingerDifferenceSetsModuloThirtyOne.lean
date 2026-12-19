/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Four intersection profiles of a Singer difference set modulo 31 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def step (v : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  (-v.2.2, v.1 - v.2.2, v.2.1)

private def powU (m : ℕ) : ZMod 5 × ZMod 5 × ZMod 5 :=
  step^[m] (1, 0, 0)

private def scale (c : ZMod 5) (v : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  (c * v.1, c * v.2.1, c * v.2.2)

private def exponents : Finset (ZMod 31) :=
  univ.filter (fun x : ZMod 31 ↦ (powU x.val).2.2 = 0)

private def D : Finset (ZMod 31) :=
  {0, 1, 3, 8, 12, 18}

private def corr (A : Finset (ZMod 31)) (a t : ZMod 31) : ℕ :=
  (A ∩ A.image (fun x ↦ a * x + t)).card

private def profile (A : Finset (ZMod 31)) (a : ZMod 31) (j : Fin 7) : ℕ :=
  ((univ : Finset (ZMod 31)).filter (fun t ↦ corr A a t = j.val)).card

private def families : Fin 4 → Finset (ZMod 31) :=
  ![{ 1, 5, 25 }, { 2, 6, 10, 16, 18, 19, 26, 28, 30 },
    { 3, 4, 7, 8, 9, 12, 13, 14, 15, 20, 21, 29 }, { 11, 17, 22, 23, 24, 27 }]

private def sizes : Fin 4 → Fin 7 → ℕ :=
  ![![0, 30, 0, 0, 0, 0, 1], ![10, 6, 15, 0, 0, 0, 0], ![7, 15, 6, 3, 0, 0, 0],
    ![6, 18, 3, 4, 0, 0, 0]]

private abbrev V :=
  ZMod 5 × ZMod 5 × ZMod 5

private def powers : Fin 32 → V :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (4, 4, 0), (0, 4, 4), (1, 1, 4), (1, 2, 1), (4, 0, 2),
    (3, 2, 0), (0, 3, 2), (3, 3, 3), (2, 0, 3), (2, 4, 0), (0, 2, 4), (1, 1, 2), (3, 4, 1),
    (4, 2, 4), (1, 0, 2), (3, 4, 0), (0, 3, 4), (1, 1, 3), (2, 3, 1), (4, 1, 3), (2, 1, 1),
    (4, 1, 1), (4, 3, 1), (4, 3, 3), (2, 1, 3), (2, 4, 1), (4, 1, 4), (1, 0, 1), (4, 0, 0)]

private theorem listP (i : Fin 32) : powU i.val = powers i := by
  have s : ∀ j : Fin 31, step (powers j.castSucc) = powers j.succ := by decide +kernel
  refine Fin.induction ?_ ?_ i
  · rfl
  · intro j ih; change step^[j.val + 1] _ = _; rw [Function.iterate_succ_apply'];
    change step (powU j.val) = _; change powU j.val = _ at ih; rw [ih, s]

private theorem small (i : ZMod 31) : powU i.val = powers (Fin.ofNat 32 i.val) := by
  have e : (Fin.ofNat 32 i.val).val = i.val := by
    change i.val % 32 = i.val
    exact Nat.mod_eq_of_lt (lt_trans i.val_lt (by decide))
  exact (congrArg powU e).symm.trans (listP _)

private theorem fieldClasses (v : V) (nv : v ≠ (0, 0, 0)) :
    ∃! i : ZMod 31, ∃ c : ZMod 5, c ≠ 0 ∧ scale c (powU i.val) = v := by
  simp_rw [small]
  exact
    (by unfold ExistsUnique; decide +kernel :
        ∀ v : V,
          v ≠ (0, 0, 0) →
            ∃! i : ZMod 31, ∃ c : ZMod 5, c ≠ 0 ∧ scale c (powers (Fin.ofNat 32 i.val)) = v)
      v nv

private theorem eqD : exponents = D := by unfold exponents; simp_rw [small]; decide +kernel

private def cacheA : ZMod 31 → ZMod 31 → ℕ :=
  ![![1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0],
    ![6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1],
    ![1, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 1, 0, 2, 2, 0, 2, 1, 0, 0, 0, 1, 0, 2, 2, 2, 1,
      2, 1],
    ![2, 1, 0, 3, 0, 1, 0, 2, 3, 3, 1, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0, 2, 2, 1, 1,
      2, 1],
    ![3, 2, 2, 1, 1, 0, 1, 1, 3, 0, 0, 1, 1, 0, 2, 1, 0, 2, 1, 1, 1, 1, 3, 0, 1, 0, 1, 2, 1,
      1, 2],
    ![1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1],
    ![2, 2, 2, 2, 0, 0, 1, 0, 2, 0, 0, 0, 2, 1, 2, 1, 2, 2, 1, 1, 0, 2, 2, 0, 2, 2, 2, 0, 2,
      1, 0],
    ![1, 3, 0, 1, 0, 1, 2, 1, 1, 2, 3, 2, 2, 1, 1, 0, 1, 1, 3, 0, 0, 1, 1, 0, 2, 1, 0, 2, 1,
      1, 1],
    ![3, 2, 0, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 0, 2, 1, 1, 1, 0, 1,
      3, 1],
    ![1, 2, 1, 3, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 0, 2, 1, 1, 1, 0, 1, 3, 1, 3, 2, 0, 1, 1,
      1, 1],
    ![2, 2, 2, 1, 2, 1, 1, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 1, 0, 2, 2, 0, 2, 1, 0, 0, 0,
      1, 0],
    ![3, 3, 0, 1, 1, 1, 3, 1, 2, 0, 2, 0, 1, 1, 0, 0, 1, 1, 1, 1, 2, 1, 1, 3, 1, 0, 1, 1, 1,
      1, 1],
    ![3, 2, 1, 2, 1, 1, 1, 1, 1, 2, 0, 1, 2, 2, 1, 1, 0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 1, 2, 1,
      3, 0],
    ![3, 3, 1, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 3, 0, 1,
      0, 2],
    ![1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 0, 2, 1, 1, 1, 0, 1, 3, 1, 3, 2, 0, 1, 1, 1, 1, 1, 2,
      1, 3],
    ![1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 3, 0, 1, 0, 2, 3, 3, 1, 1, 1, 1, 0, 2, 1, 0, 1, 1,
      1, 0],
    ![1, 2, 2, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 2, 1, 1, 2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2,
      0, 2],
    ![3, 2, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 3, 1, 3, 1, 2, 1, 1, 2, 1, 1, 3, 1, 0, 1, 1, 1, 0,
      1, 0],
    ![2, 2, 1, 1, 2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 1, 2, 2, 2, 1, 0, 1, 0, 2, 1, 0, 0,
      2, 0],
    ![2, 2, 1, 2, 1, 1, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 1, 0, 2, 2, 0, 2, 1, 0, 0, 0, 1,
      0, 2],
    ![1, 1, 1, 3, 0, 1, 0, 1, 2, 1, 1, 2, 3, 2, 2, 1, 1, 0, 1, 1, 3, 0, 0, 1, 1, 0, 2, 1, 0,
      2, 1],
    ![2, 1, 2, 1, 1, 1, 1, 1, 2, 0, 1, 2, 2, 1, 1, 0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 1, 2, 1, 3,
      0, 3],
    ![1, 1, 1, 1, 1, 0, 0, 1, 3, 1, 3, 1, 2, 1, 1, 2, 1, 1, 3, 1, 0, 1, 1, 1, 0, 1, 0, 3, 2,
      0, 1],
    ![1, 3, 1, 3, 1, 2, 1, 1, 2, 1, 1, 3, 1, 0, 1, 1, 1, 0, 1, 0, 3, 2, 0, 1, 1, 1, 1, 1, 1,
      0, 0],
    ![1, 1, 3, 3, 0, 1, 1, 1, 3, 1, 2, 0, 2, 0, 1, 1, 0, 0, 1, 1, 1, 1, 2, 1, 1, 3, 1, 0, 1,
      1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1],
    ![2, 2, 1, 1, 0, 2, 2, 0, 2, 2, 2, 0, 2, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 0, 0, 0, 2, 1,
      2, 1],
    ![1, 2, 1, 1, 3, 1, 0, 1, 1, 1, 1, 1, 3, 3, 0, 1, 1, 1, 3, 1, 2, 0, 2, 0, 1, 1, 0, 0, 1,
      1, 1],
    ![2, 2, 0, 2, 2, 2, 2, 0, 2, 1, 2, 2, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 2, 1, 1, 2, 0,
      0, 0],
    ![1, 2, 1, 3, 0, 3, 2, 1, 2, 1, 1, 1, 1, 1, 2, 0, 1, 2, 2, 1, 1, 0, 0, 1, 3, 1, 0, 1, 1,
      0, 0],
    ![1, 2, 1, 2, 2, 1, 1, 0, 2, 2, 0, 2, 2, 2, 0, 2, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 0, 0,
      0, 2]]

private theorem corrC (a t : ZMod 31) : corr D a t = cacheA a t := by
  revert a t
  decide +kernel

private theorem profileC (i : Fin 4) (a : ZMod 31) (j : Fin 7) (h : a ∈ families i) :
    profile D a j = sizes i j := by
  unfold profile; simp_rw [corrC]
  exact
    (by decide +kernel :
        ∀ i : Fin 4,
          ∀ a : ZMod 31,
            ∀ j : Fin 7,
              a ∈ families i →
                ((univ : Finset (ZMod 31)).filter (fun t ↦ cacheA a t = j.val)).card =
                  sizes i j)
      i a j h

/-- **Four intersection profiles of a Singer difference set modulo 31**

In $F=\mathbb F_5[T]/(T^3+T+1)$ let $u$ be the class of $T$. The cubic has no root and
$u^{31}=-1$. The powers $u^i$ for $0\le i<31$ represent all classes of
$F^\times/\mathbb F_5^\times$ once. Multiplication by $u$ sends $(a,b,c)$ to $(-c,a-c,b)$.
The exponents for which the coefficient of $u^2$ is zero form $D=\{0,1,3,8,12,18\}$.
Every nonzero residue modulo 31 occurs exactly once as a difference of two elements of $D$.

For $a\ne0$ put $h_j=\#\{t:|D\cap(aD+t)|=j\}$, with $0\le j\le6$. The seven counts are
$(0,30,0,0,0,0,1)$ for $a=1,5,25$; $(10,6,15,0,0,0,0)$ for $a=2,6,10,16,18,19,26,28,30$;
$(7,15,6,3,0,0,0)$ for $a=3,4,7,8,9,12,13,14,15,20,21,29$; and $(6,18,3,4,0,0,0)$ for
$a=11,17,22,23,24,27$. Exactly $(a,t)=(1,0),(5,3),(25,18)$ give $aD+t=D$.

Source: Emmanuel Kowalski, [Introduction to additive combinatorics](https://people.math.ethz.ch/~kowalski/additive-combinatorics.pdf#page=35),
§2.3, Example 2.3.9(5), p. 31. The exponent set and the four intersection profiles
for this cubic are derived here. -/
public theorem
  four_intersection_profiles_of_dilated_singer_difference_sets_modulo_thirty_one :
    let step (v : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
      (-v.2.2, v.1 - v.2.2, v.2.1)
    let powU (m : ℕ) : ZMod 5 × ZMod 5 × ZMod 5 := step^[m] (1, 0, 0)
    let scale (c : ZMod 5) (v : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
      (c * v.1, c * v.2.1, c * v.2.2)
    let exponents : Finset (ZMod 31) := univ.filter (fun x : ZMod 31 ↦ (powU x.val).2.2 = 0)
    let D : Finset (ZMod 31) := {0, 1, 3, 8, 12, 18}
    let corr (A : Finset (ZMod 31)) (a t : ZMod 31) : ℕ :=
      (A ∩ A.image (fun x ↦ a * x + t)).card
    let profile (A : Finset (ZMod 31)) (a : ZMod 31) (j : Fin 7) : ℕ :=
      ((univ : Finset (ZMod 31)).filter (fun t ↦ corr A a t = j.val)).card
    let families : Fin 4 → Finset (ZMod 31) :=
      ![{ 1, 5, 25 }, { 2, 6, 10, 16, 18, 19, 26, 28, 30 },
        { 3, 4, 7, 8, 9, 12, 13, 14, 15, 20, 21, 29 }, { 11, 17, 22, 23, 24, 27 }]
    let sizes : Fin 4 → Fin 7 → ℕ :=
      ![![0, 30, 0, 0, 0, 0, 1], ![10, 6, 15, 0, 0, 0, 0], ![7, 15, 6, 3, 0, 0, 0],
        ![6, 18, 3, 4, 0, 0, 0]]
    (∀ x : ZMod 5, x ^ 3 + x + 1 ≠ 0) ∧
      powU 31 = (-1, 0, 0) ∧
        (∀ v : ZMod 5 × ZMod 5 × ZMod 5,
            v ≠ (0, 0, 0) → ∃! i : ZMod 31, ∃ c : ZMod 5, c ≠ 0 ∧ scale c (powU i.val) = v) ∧
          exponents = D ∧
            (∀ x : ZMod 31, x ≠ 0 → ((D ×ˢ D).filter (fun p ↦ p.1 - p.2 = x)).card = 1) ∧
              (∀ a : ZMod 31, a ≠ 0 → ∃! i : Fin 4, a ∈ families i) ∧
                (∀ i : Fin 4,
                    ∀ a : ZMod 31, ∀ j : Fin 7, a ∈ families i → profile D a j = sizes i j) ∧
                  ∀ a t : ZMod 31,
                    a ≠ 0 →
                      (D.image (fun x ↦ a * x + t) = D ↔
                        (a, t) ∈ ({(1, 0), (5, 3), (25, 18)} : Finset (ZMod 31 × ZMod 31))) := by
  intro step powU scale exponents D corr profile families sizes
  exact
    ⟨by decide +kernel, by decide +kernel, fieldClasses, eqD, by decide +kernel, by
      unfold ExistsUnique; decide +kernel, profileC, by decide +kernel⟩

end MetaMathlibExt
