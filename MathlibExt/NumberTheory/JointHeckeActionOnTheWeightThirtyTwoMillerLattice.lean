/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Joint Hecke action on the weight-thirty-two Miller lattice -/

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
  times m (powq m (F4 m) 2) (times m (powq m (delta m) j) (powq m (F6 m) (2 * (2 - j))))

private def second (m : ℕ) :=
  raw m 2

private def first (m : ℕ) :=
  vec m fun n ↦ atq (raw m 1) n - atq (raw m 1) 2 * atq (second m) n

private def zeroth (m : ℕ) :=
  vec m fun n ↦
    atq (raw m 0) n - atq (raw m 0) 1 * atq (first m) n - atq (raw m 0) 2 * atq (second m) n

private def basis (i : Fin 3) (n : ℕ) : ℤ :=
  atq (![zeroth (max n 2), first (max n 2), second (max n 2)] i) n

private def Tp (p j : ℕ) (g : ℕ → ℤ) : ℤ :=
  g (p * j) + (if p ∣ j then (p : ℤ) ^ 31 * g (j / p) else 0)

private def A (p : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := fun i j ↦ Tp p j.val (basis i)

private def a2 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2147483649, 0, 19524758400; 0, 0, 2235350016; 0, 1, 39960]

private def a3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![617673396283948, 2611200, 5615943999897600; 0, 50220, 965671206912; 0, 432, 17312940]

private def t6 (g : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ d ∈ ((6 : ℕ).gcd j).divisors, ((d : ℤ) ^ 31 * g (6 * j / d ^ 2))

private def B (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (A p).submatrix Fin.succ Fin.succ

private theorem init : ∀ i j : Fin 3, basis i j.val = if i = j then 1 else 0 := by
  decide +kernel

private theorem vals : A 2 = a2 ∧ A 3 = a3 := by decide +kernel

private theorem productA : A 2 * A 3 = A 3 * A 2 := by rw [vals.1, vals.2]; decide +kernel

private theorem coprod : ∀ i j : Fin 3, (A 2 * A 3) i j = t6 (basis i) j.val := by
  rw [vals.1, vals.2]; decide +kernel

private theorem block : B 3 = 50220 • (1 : Matrix (Fin 2) (Fin 2) ℤ) + 432 • B 2 := by
  unfold B; rw [vals.1, vals.2]; decide +kernel

private theorem poly :
    (A 2).charpoly =
      (Polynomial.X - Polynomial.C (2147483649 : ℤ)) *
        (Polynomial.X ^ 2 - Polynomial.C 39960 * Polynomial.X - Polynomial.C 2235350016) :=
  by rw [vals.1]; change (a2.charmatrix).det = _; rw [Matrix.det_fin_three]; simp [a2]; ring

private theorem nonsq : ¬IsSquare (10538201664 : ℚ) := by
  rw [show (10538201664 : ℚ) = ((10538201664 : ℤ) : ℚ) by norm_num, Rat.isSquare_intCast_iff];
  rintro ⟨t, h⟩; have eq := congrArg (fun n : ℤ ↦ (n : ZMod 29)) h; push_cast at eq;
  exact (by decide +kernel : ∀ z : ZMod 29, (10538201664 : ZMod 29) ≠ z * z) _ eq

open Polynomial in
private theorem quad : Irreducible (X ^ 2 - C (39960 : ℚ) * X - C 2235350016) := by
  let p : ℚ[X] := X ^ 2 - C 39960 * X - C 2235350016
  have dg : p.natDegree = 2 := by
    have h :=
      natDegree_quadratic (R := ℚ) (a := 1) (b := -39960) (c := -2235350016) (by
    decide)
    convert h using 2; simp [p]; ring
  have nz : p ≠ 0 := by intro e; rw [e, natDegree_zero] at dg; omega
  change Irreducible p;
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three dg.ge (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have root := (mem_roots nz).mp ha
  have h : a ^ 2 - 39960 * a - 2235350016 = 0 := by
    simpa [Polynomial.IsRoot, p] using root
  apply nonsq; use 2 * a - 39960; linear_combination -4 * h

private theorem coordinates (p : ℕ) (i : Fin 3) (c : Fin 3 → ℤ)
    (h : ∀ n : ℕ, Tp p n (basis i) = ∑ j : Fin 3, c j * basis j n) : c = (A p) i := by
  funext j; change c j = Tp p j.val (basis i); rw [h]; simp [init]

/-- **Joint Hecke action on the weight-thirty-two Miller lattice**

On the weight-32 integral Miller lattice, start with $E_4^2E_6^4,E_4^2E_6^2\Delta,$
$E_4^2\Delta^2$ and eliminate the coefficients at $1,q,q^2$ to obtain the basis.
Here $E_4,E_6$ have constant coefficient one and $1728\Delta=E_4^3-E_6^2$.
Apply $a_n(T_p f)=a_{pn}(f)+[p\mid n]p^{31}a_{n/p}(f)$. On vectors acting from the right,
$T_2=\begin{pmatrix}2147483649&0&19524758400\\0&0&2235350016\\0&1&39960\end{pmatrix}$ and
$T_3=\begin{pmatrix}617673396283948&2611200&5615943999897600\\0&50220&965671206912\\
0&432&17312940\end{pmatrix}$. They commute and their product gives the three determining
coefficients of $T_6$. On the cusp space $T_3=50220I+432T_2$. The characteristic polynomial
of $T_2$ is $(X-2147483649)(X^2-39960X-2235350016)$, with both factors irreducible
over $\mathbb Q$. The echelon basis makes the recovered coordinates unique for any Hecke
image in its span. The identification with the modular-form space uses the Miller basis
and the Hecke coefficient formula.

Source: William A. Stein, [Modular Forms: A Computational Approach](https://wstein.org/books/modform/stein-modform.pdf#page=47),
Exercise 2.8, p. 33, Proposition 2.31 and Algorithm 2.37, pp. 24–26. The
finite coefficient actions and the additional joint relation are derived here. -/
public theorem joint_hecke_action_on_the_weight_thirty_two_miller_lattice :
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
      times m (powq m (F4 m) 2) (times m (powq m (delta m) j) (powq m (F6 m) (2 * (2 - j))))
    let second (m : ℕ) := raw m 2
    let first (m : ℕ) := vec m fun n ↦ atq (raw m 1) n - atq (raw m 1) 2 * atq (second m) n
    let zeroth (m : ℕ) :=
      vec m fun n ↦
        atq (raw m 0) n - atq (raw m 0) 1 * atq (first m) n -
          atq (raw m 0) 2 * atq (second m) n
    let basis (i : Fin 3) (n : ℕ) : ℤ :=
      atq (![zeroth (max n 2), first (max n 2), second (max n 2)] i) n
    let Tp (p j : ℕ) (g : ℕ → ℤ) : ℤ :=
      g (p * j) + (if p ∣ j then (p : ℤ) ^ 31 * g (j / p) else 0)
    let A (p : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := fun i j ↦ Tp p j.val (basis i)
    let a2 : Matrix (Fin 3) (Fin 3) ℤ :=
      !![2147483649, 0, 19524758400; 0, 0, 2235350016; 0, 1, 39960]
    let a3 : Matrix (Fin 3) (Fin 3) ℤ :=
      !![617673396283948, 2611200, 5615943999897600; 0, 50220, 965671206912; 0, 432, 17312940]
    let t6 (g : ℕ → ℤ) (j : ℕ) : ℤ :=
      ∑ d ∈ ((6 : ℕ).gcd j).divisors, ((d : ℤ) ^ 31 * g (6 * j / d ^ 2))
    let B (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := (A p).submatrix Fin.succ Fin.succ
    (∀ i j : Fin 3, basis i j.val = if i = j then 1 else 0) ∧
      A 2 = a2 ∧
        A 3 = a3 ∧
          A 2 * A 3 = A 3 * A 2 ∧
            (∀ i j : Fin 3, (A 2 * A 3) i j = t6 (basis i) j.val) ∧
              B 3 = 50220 • (1 : Matrix (Fin 2) (Fin 2) ℤ) + 432 • B 2 ∧
                (A 2).charpoly =
                    (Polynomial.X - Polynomial.C (2147483649 : ℤ)) *
                      (Polynomial.X ^ 2 - Polynomial.C 39960 * Polynomial.X -
                        Polynomial.C 2235350016) ∧
                  Irreducible (Polynomial.X - Polynomial.C (2147483649 : ℚ)) ∧
                    Irreducible
                        (Polynomial.X ^ 2 - Polynomial.C (39960 : ℚ) * Polynomial.X -
                          Polynomial.C 2235350016) ∧
                      (∀ p i (c : Fin 3 → ℤ),
                        (∀ n : ℕ, Tp p n (basis i) = ∑ j : Fin 3, c j * basis j n) →
                          c = (A p) i) := by
  intro atq vec unitq times powq sigma F4 F6 delta raw second first zeroth basis Tp A a2 a3 t6
    B
  exact
    ⟨init, vals.1, vals.2, productA, coprod, block, poly, Polynomial.irreducible_X_sub_C _,
      quad, coordinates⟩

end MetaMathlibExt
