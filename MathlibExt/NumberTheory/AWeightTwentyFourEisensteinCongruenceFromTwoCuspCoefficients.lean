/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # A weight-twenty-four Eisenstein congruence from two cusp coefficients -/

namespace MetaMathlibExt
open Finset

private def atq (a : Array ℤ) (n : ℕ) : ℤ :=
  a[n]?.getD 0

private def vec (m : ℕ) (f : ℕ → ℤ) : Array ℤ :=
  ((List.range (m + 1)).map f).toArray

private def unitq (m : ℕ) :=
  vec m (fun i ↦ if i = 0 then 1 else 0)

private def times (m : ℕ) (a b : Array ℤ) :=
  vec m fun n ↦ ∑ i ∈ range (n + 1), (atq a i * atq b (n - i))

private def powq (m : ℕ) (a : Array ℤ) (j : ℕ) : Array ℤ :=
  Nat.rec (unitq m) (fun _ t ↦ times m t a) j

private def sigma (k n : ℕ) : ℤ :=
  ∑ i ∈ n.divisors, (i : ℤ) ^ k

private def F4 (m : ℕ) :=
  vec m fun n ↦ if n = 0 then 1 else 240 * sigma 3 n

private def F6 (m : ℕ) :=
  vec m fun n ↦ if n = 0 then 1 else -504 * sigma 5 n

private def delta (m : ℕ) :=
  vec m fun n ↦ (atq (powq m (F4 m) 3) n - atq (powq m (F6 m) 2) n) / 1728

private def raw (m j : ℕ) :=
  times m (powq m (F4 m) 0) (times m (powq m (delta m) j) (powq m (F6 m) (2 * (2 - j))))

private def second (m : ℕ) :=
  raw m 2

private def first (m : ℕ) :=
  vec m fun n ↦ atq (raw m 1) n - atq (raw m 1) 2 * atq (second m) n

private def zeroth (m : ℕ) :=
  vec m fun n ↦
    atq (raw m 0) n - atq (raw m 0) 1 * atq (first m) n - atq (raw m 0) 2 * atq (second m) n

private def basis (i : Fin 3) (n : ℕ) : ℤ :=
  atq (![zeroth (max n 2), first (max n 2), second (max n 2)] i) n

private def f (n : ℕ) : ℤ :=
  basis 1 n + 8388609 * basis 2 n

private def eis (n : ℕ) : ℤ :=
  if n = 0 then 236364091 else 131040 * sigma 23 n

private def Miller (g : ℕ → ℤ) : Prop :=
  ∃ a : Fin 3 → ℤ, ∀ n : ℕ, g n = ∑ i : Fin 3, a i * basis i n

private theorem leading : ∀ i j : Fin 3, basis i j.val = if i = j then 1 else 0 := by
  decide +kernel

private theorem fs : ∀ i : Fin 3, f (i.val + 1) = (![1, 8388609, -402457572] i : ℤ) := by
  decide +kernel

private theorem sharp :
    ∀ i : Fin 3,
      sigma 23 (i.val + 3) - f (i.val + 3) = 236364091 * (![400, 297675, 50435136] i : ℤ) :=
  by decide +kernel

private theorem extract (a : Fin 3 → ℤ) (h : ∀ n, eis n = ∑ i : Fin 3, a i * basis i n) :
    ∀ j : Fin 3, a j = eis j.val := by intro j; rw [h]; simp [leading]

private theorem obstruction (m : ℤ) (h : ∀ n : ℕ, 0 < n → m ∣ sigma 23 n - f n) :
    m ∣ 236364091 := by
  have a := h 3 (by decide); have b := h 4 (by decide); have c := h 5 (by decide)
  have A := sharp 0; have B := sharp 1; have C := sharp 2
  change sigma 23 3 - f 3 = 236364091 * 400 at A;
  change sigma 23 4 - f 4 = 236364091 * 297675 at B;
  change sigma 23 5 - f 5 = 236364091 * 50435136 at C
  rw [A] at a; rw [B] at b; rw [C] at c
  obtain ⟨u, eu⟩ := a; obtain ⟨v, ev⟩ := b; obtain ⟨w, ew⟩ := c
  refine ⟨18156649 * (3721 * u - 5 * v) - 9 * w, ?_⟩;
  linear_combination 18156649 * (3721 * eu - 5 * ev) - 9 * ew

private theorem criterion (h : Miller eis) (m : ℤ) :
    (∀ n : ℕ, 0 < n → m ∣ sigma 23 n - f n) ↔ m ∣ 236364091 := by
  constructor
  · exact obstruction m
  · intro dv n hn; obtain ⟨a, E⟩ := h; have c := extract a E
    have a0 : a 0 = 236364091 := (c 0).trans (by
    decide +kernel)
    have a1 : a 1 = 131040 := (c 1).trans (by
    decide +kernel)
    have a2 : a 2 = 131040 * 8388609 := (c 2).trans (by decide +kernel)
    have z := E n; rw [eis, ite_eq_right (by omega), Fin.sum_univ_three, a0, a1, a2] at z
    have q : 131040 * (sigma 23 n - f n) = 236364091 * basis 0 n := by
      unfold f
      linear_combination z
    have cop : IsCoprime (236364091 : ℤ) 131040 :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)
    exact dvd_trans dv (cop.dvd_of_dvd_mul_left ⟨_, q⟩)

/-- **A weight-twenty-four Eisenstein congruence from two cusp coefficients**

Use the weight-24 Miller basis $f_0,f_1,f_2$, with
$f_2=\Delta^2$, $f_1=\Delta E_6^2+1032\Delta^2$, and $F=f_1+8388609f_2$.
The normalized $E_4,E_6$ have coefficients $240\sigma_3(n),-504\sigma_5(n)$ for $n>0$,
and $1728\Delta=E_4^3-E_6^2$. The first three positive coefficients of $F$ are
$1,8388609,-402457572$. Write $B=236364091=103\cdot2294797$ and $C=131040$.
Assume the scaled Eisenstein series $B+C\sum_{n>0}\sigma_{23}(n)q^n$ belongs to the
integral Miller lattice. The coefficients at $1,q,q^2$, through the level-one bound
$\lfloor24/12\rfloor=2$, then give $a_n(F)\equiv\sigma_{23}(n)\pmod B$ for all $n>0$.
This modulus is sharp: at $n=3,4,5$ the differences divided by $B$ are
$400,297675,50435136$, with gcd one. No finite truncation is used as an all-index proof.

Source: William A. Stein, [Modular Forms: A Computational Approach](https://wstein.org/books/modform/stein-modform.pdf#page=34),
Proposition 2.7, Lemma 2.20, Remark 2.21 and Example 2.22, pp. 15, 20–21. -/
public theorem a_weight_twenty_four_eisenstein_congruence_from_two_cusp_coefficients :
    let atq (a : Array ℤ) (n : ℕ) : ℤ := a[n]?.getD 0
    let vec (m : ℕ) (f : ℕ → ℤ) : Array ℤ := ((List.range (m + 1)).map f).toArray
    let unitq (m : ℕ) := vec m (fun i ↦ if i = 0 then 1 else 0)
    let times (m : ℕ) (a b : Array ℤ) :=
      vec m fun n ↦ ∑ i ∈ range (n + 1), (atq a i * atq b (n - i))
    let powq (m : ℕ) (a : Array ℤ) (j : ℕ) : Array ℤ :=
      Nat.rec (unitq m) (fun _ t ↦ times m t a) j
    let sigma (k n : ℕ) : ℤ := ∑ i ∈ n.divisors, (i : ℤ) ^ k
    let F4 (m : ℕ) := vec m fun n ↦ if n = 0 then 1 else 240 * sigma 3 n
    let F6 (m : ℕ) := vec m fun n ↦ if n = 0 then 1 else -504 * sigma 5 n
    let delta (m : ℕ) :=
      vec m fun n ↦ (atq (powq m (F4 m) 3) n - atq (powq m (F6 m) 2) n) / 1728
    let raw (m j : ℕ) :=
      times m (powq m (F4 m) 0) (times m (powq m (delta m) j) (powq m (F6 m) (2 * (2 - j))))
    let second (m : ℕ) := raw m 2
    let first (m : ℕ) := vec m fun n ↦ atq (raw m 1) n - atq (raw m 1) 2 * atq (second m) n
    let zeroth (m : ℕ) :=
      vec m fun n ↦
        atq (raw m 0) n - atq (raw m 0) 1 * atq (first m) n -
          atq (raw m 0) 2 * atq (second m) n
    let basis (i : Fin 3) (n : ℕ) : ℤ :=
      atq (![zeroth (max n 2), first (max n 2), second (max n 2)] i) n
    let f (n : ℕ) : ℤ := basis 1 n + 8388609 * basis 2 n
    let eis (n : ℕ) : ℤ := if n = 0 then 236364091 else 131040 * sigma 23 n
    let Miller (g : ℕ → ℤ) : Prop :=
      ∃ a : Fin 3 → ℤ, ∀ n : ℕ, g n = ∑ i : Fin 3, a i * basis i n
    (∀ i j : Fin 3, basis i j.val = if i = j then 1 else 0) ∧
      (∀ i : Fin 3, f (i.val + 1) = (![1, 8388609, -402457572] i : ℤ)) ∧
        (∀ i : Fin 3,
            sigma 23 (i.val + 3) - f (i.val + 3) =
              236364091 * (![400, 297675, 50435136] i : ℤ)) ∧
          (236364091 : ℤ) = 103 * 2294797 ∧
            (24 : ℕ) / 12 = 2 ∧
              (Miller eis →
                ∀ m : ℤ, (∀ n : ℕ, 0 < n → m ∣ sigma 23 n - f n) ↔ m ∣ 236364091) := by
  intro atq vec unitq times powq sigma F4 F6 delta raw second first zeroth basis f eis Miller
  exact ⟨leading, fs, sharp, by decide, by decide, criterion⟩

end MetaMathlibExt
