/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Relations among elementary transvections in special linear groups

Let `R` be a commutative ring and let `i, j, k` be pairwise distinct indices. Write
`E_ab(c) = Matrix.SpecialLinearGroup.transvection hab c` for the elementary transvection
`1 + c e_ab`. This file records the classical relations used to compare almost-invariant
vectors of different root subgroups (as in Shalom's and Burger's proofs of property (T) for
`SL₃`).

* `columnTransvection hik hjk (x, y) = E_ik(x) E_jk(y)` is additive in `(x, y)`
  (`columnTransvection_add`): the transvections in one column commute.
* `E_ij(c)` and `E_ji(c)` act on these products by the transvections `(x, y) ↦ (x + c y, y)` and
  `(x, y) ↦ (x, y + c x)` of `R × R` (`transvection_mul_columnTransvection`,
  `transvection_mul_columnTransvection_swap`).
* The commutator relation `E_ij(a) E_jk(b) E_ij(-a) E_jk(-b) = E_ik(a b)`
  (`transvection_commutator`).
* `card_le_card_specialLinearGroup`: if there are two distinct indices, `|R| ≤ |SL_n(R)|`.

## References

* Y. Shalom, *Bounded generation and Kazhdan's property (T)*, Publ. Math. IHÉS 90 (1999),
  145–168.
* J. Milnor, *Introduction to algebraic K-theory*, Ann. of Math. Stud. 72, Princeton University
  Press (1971), §5 (the relations defining the Steinberg group).
-/

namespace Matrix.SpecialLinearGroup

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] {i j k : ι}

private theorem coe_transvection_mul_transvection_of_ne {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (x y : R) :
    ((transvection hij x * transvection hkl y : SpecialLinearGroup ι R) : Matrix ι ι R) =
      1 + single i j x + single k l y := by
  simp only [coe_mul, transvection_coe, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_of_ne _ _ _ _ hjk, add_zero, add_assoc]

/-- **Transvections in one column commute.** Let $R$ be a commutative ring, $\iota$ a finite index
set, and for distinct $a, b \in \iota$ and $c \in R$ let $E_{ab}(c) = 1 + c\, e_{ab}$ be the
elementary transvection in $\mathrm{SL}_\iota(R)$, where $e_{ab}$ is the matrix unit. If
$i, j, k \in \iota$ with $i \ne k$ and $j \ne k$, then $E_{ik}(x) E_{jk}(y) = E_{jk}(y) E_{ik}(x)$
for all $x, y \in R$; the case $i = j$ is included. -/
theorem transvection_mul_transvection_comm_of_col (hik : i ≠ k) (hjk : j ≠ k) (x y : R) :
    transvection hik x * transvection hjk y = transvection hjk y * transvection hik x := by
  apply Subtype.ext
  rw [coe_transvection_mul_transvection_of_ne hik hjk hjk.symm,
    coe_transvection_mul_transvection_of_ne hjk hik hik.symm]
  abel

/-- **Product of two transvections in one column.** Let $R$ be a commutative ring, $\iota$ a finite
index set, and for distinct $a, b \in \iota$ and $c \in R$ let $E_{ab}(c) = 1 + c\, e_{ab}$ be
the elementary transvection in $\mathrm{SL}_\iota(R)$, where $e_{ab}$ is the matrix unit. For
$i, j, k \in \iota$ with $i \ne k$ and $j \ne k$, the map $R^2 \to \mathrm{SL}_\iota(R)$,
$(x, y) \mapsto E_{ik}(x) E_{jk}(y)$; the case $i = j$ is included. -/
def columnTransvection (hik : i ≠ k) (hjk : j ≠ k) (v : R × R) : SpecialLinearGroup ι R :=
  transvection hik v.1 * transvection hjk v.2

/-- **The product of two transvections in one column is additive.** Let $R$ be a commutative ring,
$\iota$ a finite index set, and for distinct $a, b \in \iota$ and $c \in R$ let
$E_{ab}(c) = 1 + c\, e_{ab}$ be the elementary transvection in $\mathrm{SL}_\iota(R)$, where
$e_{ab}$ is the matrix unit. For $i, j, k \in \iota$ with $i \ne k$ and $j \ne k$, write
$P(x, y) = E_{ik}(x) E_{jk}(y)$. Then $P(v + w) = P(v) P(w)$ for all $v, w \in R^2$. -/
theorem columnTransvection_add (hik : i ≠ k) (hjk : j ≠ k) (v w : R × R) :
    columnTransvection hik hjk (v + w) =
      columnTransvection hik hjk v * columnTransvection hik hjk w := by
  simp only [columnTransvection, Prod.fst_add, Prod.snd_add, transvection_add]
  rw [mul_assoc, mul_assoc, ← mul_assoc (transvection hik w.1),
    transvection_mul_transvection_comm_of_col hik hjk w.1 v.2]
  simp only [mul_assoc]

theorem columnTransvection_fst (hik : i ≠ k) (hjk : j ≠ k) (x : R) :
    columnTransvection hik hjk (x, 0) = transvection hik x := by
  simp [columnTransvection, transvection_coeff_zero]

theorem columnTransvection_snd (hik : i ≠ k) (hjk : j ≠ k) (y : R) :
    columnTransvection hik hjk (0, y) = transvection hjk y := by
  simp [columnTransvection, transvection_coeff_zero]

/-- **Conjugating a column by a transvection between its rows.** Let $R$ be a commutative ring,
$\iota$ a finite index set, and for distinct $a, b \in \iota$ and $c \in R$ let
$E_{ab}(c) = 1 + c\, e_{ab}$ be the elementary transvection in $\mathrm{SL}_\iota(R)$, where
$e_{ab}$ is the matrix unit. For pairwise distinct $i, j, k \in \iota$ and all $c, x, y \in R$,

$$E_{ij}(c)\, E_{ik}(x) E_{jk}(y) = E_{ik}(x + c y) E_{jk}(y)\, E_{ij}(c).$$ -/
theorem transvection_mul_columnTransvection (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : R)
    (v : R × R) :
    transvection hij c * columnTransvection hik hjk v =
      columnTransvection hik hjk (v.1 + c * v.2, v.2) * transvection hij c := by
  apply Subtype.ext
  simp only [columnTransvection, coe_mul, transvection_coe, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hjk.symm, add_zero,
    single_add]
  abel

/-- **Conjugating a column by the opposite transvection between its rows.** Let $R$ be a commutative
ring, $\iota$ a finite index set, and for distinct $a, b \in \iota$ and $c \in R$ let
$E_{ab}(c) = 1 + c\, e_{ab}$ be the elementary transvection in $\mathrm{SL}_\iota(R)$, where
$e_{ab}$ is the matrix unit. For pairwise distinct $i, j, k \in \iota$ and all $c, x, y \in R$,

$$E_{ji}(c)\, E_{ik}(x) E_{jk}(y) = E_{ik}(x) E_{jk}(y + c x)\, E_{ji}(c).$$ -/
theorem transvection_mul_columnTransvection_swap (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c : R) (v : R × R) :
    transvection hij.symm c * columnTransvection hik hjk v =
      columnTransvection hik hjk (v.1, v.2 + c * v.1) * transvection hij.symm c := by
  apply Subtype.ext
  simp only [columnTransvection, coe_mul, transvection_coe, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
    single_mul_single_of_ne _ _ _ _ hjk.symm, add_zero, single_add]
  abel

/-- **Commutator relation for elementary transvections.** Let $R$ be a commutative ring, $\iota$ a
finite index set, and for distinct $a, b \in \iota$ and $c \in R$ let
$E_{ab}(c) = 1 + c\, e_{ab}$ be the elementary transvection in $\mathrm{SL}_\iota(R)$, where
$e_{ab}$ is the matrix unit. For pairwise distinct $i, j, k \in \iota$ and all $a, b \in R$,

$$E_{ij}(a)\, E_{jk}(b)\, E_{ij}(-a)\, E_{jk}(-b) = E_{ik}(a b).$$

Source: one of the relations defining the Steinberg group in §5 of J. Milnor, *Introduction to
algebraic K-theory*, Ann. of Math. Stud. 72, Princeton University Press (1971). -/
theorem transvection_commutator (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    transvection hij a * transvection hjk b * transvection hij (-a) * transvection hjk (-b) =
      transvection hik (a * b) := by
  apply Subtype.ext
  simp only [coe_mul, transvection_coe, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hjk.symm, single_mul_single_of_ne _ _ _ _ hik.symm, add_zero,
    neg_mul, mul_neg, ← single_neg]
  abel

/-- **A special linear group with two indices has at least as many elements as its ring.** Let $R$
be a finite commutative ring and $\iota$ a finite index set with two distinct elements. Then
$\lvert R \rvert \le \lvert \mathrm{SL}_\iota(R) \rvert$, where $\mathrm{SL}_\iota(R)$ is the group
of $\iota \times \iota$ matrices over $R$ of determinant $1$. -/
theorem card_le_card_specialLinearGroup [Fintype R] [DecidableEq R] (hij : i ≠ j) :
    Fintype.card R ≤ Fintype.card (SpecialLinearGroup ι R) := by
  refine Fintype.card_le_of_injective (fun c => transvection hij c) fun c d h => ?_
  have := congrArg (fun A : SpecialLinearGroup ι R => (A : Matrix ι ι R) i j) h
  simpa [transvection_coe, one_apply_ne hij] using this

end Matrix.SpecialLinearGroup

end
