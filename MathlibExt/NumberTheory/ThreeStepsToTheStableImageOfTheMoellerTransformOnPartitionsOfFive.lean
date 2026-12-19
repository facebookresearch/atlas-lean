/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Three iterations to the stable image of the Möller transform on partitions of five -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def part : Fin 7 → List ℕ :=
  ![([5] : List ℕ), ([4, 1] : List ℕ), ([3, 2] : List ℕ), ([3, 1, 1] : List ℕ),
    ([2, 2, 1] : List ℕ), ([2, 1, 1, 1] : List ℕ), ([1, 1, 1, 1, 1] : List ℕ)]

private def alt (w : Fin 5 → ℤ) : ℤ :=
  if (∀ i, 0 ≤ w i ∧ w i < 5) ∧ Function.Injective w then
    (-1) ^ (((univ : Finset (Fin 5 × Fin 5)).filter (fun p ↦ p.1 < p.2 ∧ w p.1 < w p.2)).card)
  else 0

private def coef : List ℕ → (Fin 5 → ℤ) → ℤ :=
  List.rec alt
    (fun d _ prev w ↦ ∑ i : Fin 5, prev (fun j ↦ w j - (if j = i then (d : ℤ) else 0)))

private def chi (a b : Fin 7) : ℤ :=
  coef (part b) (fun i ↦ ((part a)[i.val]?.getD 0 : ℕ) + (4 : ℤ) - i.val)

private def z (b : Fin 7) : ℕ :=
  ∏ d ∈ range 5, (d + 1) ^ ((part b).count (d + 1)) * (((part b).count (d + 1)).factorial)

private def M : Matrix (Fin 7) (Fin 7) ℚ := fun i j ↦
  (Int.cast (R := ℚ) (chi i j)) ^ 2 / (Nat.cast (R := ℚ) (z j))

private def W : Matrix (Fin 7) (Fin 7) ℚ :=
  !![24, 30, 20, 20, 15, 10, 1;
    24, 0, 20, 20, 0, 40, 16;
    0, 30, 20, 20, 15, 10, 25;
    24, 0, 0, 0, 60, 0, 36;
    0, 30, 20, 20, 15, 10, 25;
    24, 0, 20, 20, 0, 40, 16;
    24, 30, 20, 20, 15, 10, 1]

private def rk : Fin 5 → ℕ :=
  ![7, 4, 3, 2, 2]

private abbrev Mat :=
  Matrix (Fin 7) (Fin 7) ℚ

private def charTab : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1;
    -1, 0, -1, 1, 0, 2, 4;
    0, -1, 1, -1, 1, 1, 5;
    1, 0, 0, 0, -2, 0, 6;
    0, 1, -1, -1, 1, -1, 5;
    -1, 0, 1, 1, 0, -2, 4;
    1, -1, -1, 1, 1, -1, 1]

private theorem charC (i j : Fin 7) : chi i j = charTab i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private def mat : Mat :=
  !![1 / 5, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 1 / 120;
    1 / 5, 0, 1 / 6, 1 / 6, 0, 1 / 3, 2 / 15;
    0, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 5 / 24;
    1 / 5, 0, 0, 0, 1 / 2, 0, 3 / 10;
    0, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 5 / 24;
    1 / 5, 0, 1 / 6, 1 / 6, 0, 1 / 3, 2 / 15;
    1 / 5, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 1 / 120]

private theorem eqM : M = mat := by
  ext i j
  change (Int.cast (R := ℚ) (chi i j)) ^ 2 / (Nat.cast (R := ℚ) (z j)) = mat i j; rw [charC];
  fin_cases i <;> fin_cases j <;> decide +kernel

private def pw : Fin 5 → Mat :=
  ![!![1, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 1],
    !![1 / 5, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 1 / 120;
      1 / 5, 0, 1 / 6, 1 / 6, 0, 1 / 3, 2 / 15;
      0, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 5 / 24;
      1 / 5, 0, 0, 0, 1 / 2, 0, 3 / 10;
      0, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 5 / 24;
      1 / 5, 0, 1 / 6, 1 / 6, 0, 1 / 3, 2 / 15;
      1 / 5, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 1 / 120],
    !![17 / 120, 1 / 8, 5 / 36, 5 / 36, 7 / 48, 11 / 72, 113 / 720;
      1 / 6, 1 / 8, 5 / 36, 5 / 36, 7 / 48, 11 / 72, 19 / 144;
      17 / 120, 1 / 8, 5 / 36, 5 / 36, 7 / 48, 11 / 72, 113 / 720;
      1 / 10, 1 / 4, 1 / 6, 1 / 6, 1 / 8, 1 / 12, 13 / 120;
      17 / 120, 1 / 8, 5 / 36, 5 / 36, 7 / 48, 11 / 72, 113 / 720;
      1 / 6, 1 / 8, 5 / 36, 5 / 36, 7 / 48, 11 / 72, 19 / 144;
      17 / 120, 1 / 8, 5 / 36, 5 / 36, 7 / 48, 11 / 72, 113 / 720],
    !![103 / 720, 7 / 48, 31 / 216, 31 / 216, 41 / 288, 61 / 432, 607 / 4320;
      103 / 720, 7 / 48, 31 / 216, 31 / 216, 41 / 288, 61 / 432, 607 / 4320;
      103 / 720, 7 / 48, 31 / 216, 31 / 216, 41 / 288, 61 / 432, 607 / 4320;
      17 / 120, 1 / 8, 5 / 36, 5 / 36, 7 / 48, 11 / 72, 113 / 720;
      103 / 720, 7 / 48, 31 / 216, 31 / 216, 41 / 288, 61 / 432, 607 / 4320;
      103 / 720, 7 / 48, 31 / 216, 31 / 216, 41 / 288, 61 / 432, 607 / 4320;
      103 / 720, 7 / 48, 31 / 216, 31 / 216, 41 / 288, 61 / 432, 607 / 4320],
    !![617 / 4320, 41 / 288, 185 / 1296, 185 / 1296, 247 / 1728, 371 / 2592, 3713 / 25920;
      617 / 4320, 41 / 288, 185 / 1296, 185 / 1296, 247 / 1728, 371 / 2592, 3713 / 25920;
      617 / 4320, 41 / 288, 185 / 1296, 185 / 1296, 247 / 1728, 371 / 2592, 3713 / 25920;
      103 / 720, 7 / 48, 31 / 216, 31 / 216, 41 / 288, 61 / 432, 607 / 4320;
      617 / 4320, 41 / 288, 185 / 1296, 185 / 1296, 247 / 1728, 371 / 2592, 3713 / 25920;
      617 / 4320, 41 / 288, 185 / 1296, 185 / 1296, 247 / 1728, 371 / 2592, 3713 / 25920;
      617 / 4320, 41 / 288, 185 / 1296, 185 / 1296, 247 / 1728, 371 / 2592, 3713 / 25920]]

private theorem pwM (i : Fin 5) : M ^ i.val = pw i := by
  have e : ∀ j : Fin 4, pw j.castSucc * mat = pw j.succ := by decide +kernel
  refine Fin.induction ?_ ?_ i
  · change M ^ 0 = _; rw [pow_zero]; decide +kernel
  · intro j ih; change M ^ (j.val + 1) = _; rw [pow_succ]; change M ^ j.val = _ at ih;
    rw [ih, eqM]; exact e j

private theorem rankCert {r : ℕ} (X : Mat) (A : Matrix (Fin 7) (Fin r) ℚ)
    (B : Matrix (Fin r) (Fin 7) ℚ) (L : Matrix (Fin r) (Fin 7) ℚ)
    (R : Matrix (Fin 7) (Fin r) ℚ) (h : X = A * B) (q : L * X * R = 1) : X.rank = r := by
  apply le_antisymm
  · rw [h];
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  · have h1 : (L * X * R).rank ≤ X.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _);
    simpa [q, Matrix.rank_one] using h1

private theorem rank1 : (pw 1).rank = 4 := by
  apply
      rankCert (pw 1)
        (!![1 / 5, 1 / 4, 1 / 6, 1 / 8;
          1 / 5, 0, 1 / 6, 0;
          0, 1 / 4, 1 / 6, 1 / 8;
          1 / 5, 0, 0, 1 / 2;
          0, 1 / 4, 1 / 6, 1 / 8;
          1 / 5, 0, 1 / 6, 0;
          1 / 5, 1 / 4, 1 / 6, 1 / 8])
        (!![1, 0, 0, 0, 0, 0, -1;
          0, 1, 0, 0, 0, -1, -1;
          0, 0, 1, 1, 0, 2, 2;
          0, 0, 0, 0, 1, 0, 1])
        (!![5, 0, -5, 0, 0, 0, 0;
          5, -4, -1, -1, 0, 0, 0;
          -6, 6, 6, 0, 0, 0, 0;
          -2, 0, 2, 2, 0, 0, 0])
        (!![1, 0, 0, 0;
          0, 1, 0, 0;
          0, 0, 1, 0;
          0, 0, 0, 0;
          0, 0, 0, 1;
          0, 0, 0, 0;
          0, 0, 0, 0]) <;>
    decide +kernel

private theorem rank2 : (pw 2).rank = 3 := by
  apply
      rankCert (pw 2)
        (!![17 / 120, 1 / 8, 5 / 36;
          1 / 6, 1 / 8, 5 / 36;
          17 / 120, 1 / 8, 5 / 36;
          1 / 10, 1 / 4, 1 / 6;
          17 / 120, 1 / 8, 5 / 36;
          1 / 6, 1 / 8, 5 / 36;
          17 / 120, 1 / 8, 5 / 36])
        (!![1, 0, 0, 0, 0, 0, -1;
          0, 1, 0, 0, -1 / 2, -1, -3 / 2;
          0, 0, 1, 1, 3 / 2, 2, 7 / 2])
        (!![-40, 40, 0, 0, 0, 0, 0; -40, 28, 0, 10, 0, 0, 0; 84, -66, 0, -9, 0, 0, 0])
        (!![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0]) <;>
    decide +kernel

private theorem rank3 : (pw 3).rank = 2 := by
  apply
      rankCert (pw 3)
        (!![103 / 720, 7 / 48;
          103 / 720, 7 / 48;
          103 / 720, 7 / 48;
          17 / 120, 1 / 8;
          103 / 720, 7 / 48;
          103 / 720, 7 / 48;
          103 / 720, 7 / 48])
        (!![1, 0, 5 / 6, 5 / 6, 5 / 4, 5 / 3, 23 / 12;
          0, 1, 1 / 6, 1 / 6, -1 / 4, -2 / 3, -11 / 12])
        (!![-45, 0, 0, 105 / 2, 0, 0, 0; 51, 0, 0, -103 / 2, 0, 0, 0])
        (!![1, 0; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0]) <;>
    decide +kernel

private theorem rank4 : (pw 4).rank = 2 := by
  apply
      rankCert (pw 4)
        (!![617 / 4320, 41 / 288;
          617 / 4320, 41 / 288;
          617 / 4320, 41 / 288;
          103 / 720, 7 / 48;
          617 / 4320, 41 / 288;
          617 / 4320, 41 / 288;
          617 / 4320, 41 / 288])
        (!![1, 0, 5 / 6, 5 / 6, 5 / 4, 5 / 3, 23 / 12;
          0, 1, 1 / 6, 1 / 6, -1 / 4, -2 / 3, -11 / 12])
        (!![315, 0, 0, -615 / 2, 0, 0, 0; -309, 0, 0, 617 / 2, 0, 0, 0])
        (!![1, 0; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0]) <;>
    decide +kernel

private def simB : Mat :=
  !![1, 0, -1 / 24, -5 / 6, 0, 1, 1;
    1, -1 / 48, 0, -1 / 6, 0, 1, 1;
    1, 0, 1 / 8, 1, -1, -2, 1;
    -6, 1 / 24, -1 / 6, 0, 1, 0, 1;
    1, 0, 1 / 8, 0, 0, -1, 1;
    1, -1 / 48, 0, 0, 0, 0, 1;
    1, 0, -1 / 24, 0, 0, 1, 1]

private def simI : Mat :=
  !![-3 / 70, -9 / 14, -1 / 7, -1 / 7, 3 / 28, 5 / 14, 71 / 140;
    24 / 5, -24, 0, 0, 12, -24, 156 / 5;
    -12 / 5, 12, 0, 0, 6, -12, -18 / 5;
    -6 / 5, 0, 0, 0, 0, 0, 6 / 5;
    -1, -1, -1, 0, 1, 1, 1;
    -1 / 5, 1, 0, 0, 0, -1, 1 / 5;
    1 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7]

private def J : Mat :=
  !![-1 / 6, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1]

private theorem cp :
    M.charpoly =
      Polynomial.X ^ 5 * (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / 6)) := by
  have j : simI * M * simB = J := by rw [eqM]; decide +kernel
  have id : simB * simI = 1 := by decide +kernel
  have c : J.charpoly = M.charpoly := by
    rw [← j, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, id, Matrix.one_mul]
  rw [← c,
    Matrix.charpoly_of_isUpperTriangular J
      (by
  unfold Matrix.IsUpperTriangular; decide +kernel)]
  have negC : Polynomial.C (-1 / 6 : ℚ) = -Polynomial.C (1 / 6 : ℚ) := by
    rw [← map_neg]; norm_num
  simp [Fin.prod_univ_succ, J, negC]; ring

private theorem ranks (i : Fin 5) : (M ^ i.val).rank = rk i := by
  fin_cases i
  · change (M ^ 0).rank = 7; rw [pow_zero, Matrix.rank_one]; rfl
  · exact (congrArg Matrix.rank (pwM 1)).trans rank1
  · exact (congrArg Matrix.rank (pwM 2)).trans rank2
  · exact (congrArg Matrix.rank (pwM 3)).trans rank3
  · exact (congrArg Matrix.rank (pwM 4)).trans rank4

/-- **Three iterations to the stable image of the Möller transform on partitions of five**

For partitions $5,41,32,311,221,2111,11111$ in that order, set
$M_{\lambda\mu}=\chi_\lambda(\mu)^2/\prod_j j^{m_j}m_j!$, with $m_j$ the multiplicity of $j$.
Use as input Frobenius' rule: $\chi_\lambda(\mu)$ is the coefficient at
$\lambda+(4,3,2,1,0)$ in $\prod_{i<j}(x_i-x_j)\prod_{d\in\mu}\sum_i x_i^d$.
The computation gives
$$120M=\begin{pmatrix}24&30&20&20&15&10&1\\24&0&20&20&0&40&16\\0&30&20&20&15&10&25\\
24&0&0&0&60&0&36\\0&30&20&20&15&10&25\\24&0&20&20&0&40&16\\24&30&20&20&15&10&1\end{pmatrix}.$$
The ranks of $I,M,M^2,M^3,M^4$ are $7,4,3,2,2$, and the characteristic polynomial is
$T^5(T-1)(T+1/6)$. Thus the image stabilizes first at the third power. If $J$ has
every entry equal to one, $6M^4+M^3=J$, so $(6M^4+M^3)f/7$ is the constant mean of $f$.

Source: Don Zagier, [Partitions, quasimodular forms, and the Bloch–Okounkov theorem](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/s11139-015-9730-8/bloch-okounkov-print.pdf#page=20),
§9, p. 364, equation (45) and Theorem 7. The size-five character computation,
ranks, averaging identity and stable image are derived here. -/
public theorem
  three_steps_to_the_stable_image_of_the_moeller_transform_on_partitions_of_five :
    let part : Fin 7 → List ℕ :=
      ![([5] : List ℕ), ([4, 1] : List ℕ), ([3, 2] : List ℕ), ([3, 1, 1] : List ℕ),
        ([2, 2, 1] : List ℕ), ([2, 1, 1, 1] : List ℕ), ([1, 1, 1, 1, 1] : List ℕ)]
    let alt (w : Fin 5 → ℤ) : ℤ :=
      if (∀ i, 0 ≤ w i ∧ w i < 5) ∧ Function.Injective w then
        (-1) ^
          (((univ : Finset (Fin 5 × Fin 5)).filter (fun p ↦ p.1 < p.2 ∧ w p.1 < w p.2)).card)
      else 0
    let coef : List ℕ → (Fin 5 → ℤ) → ℤ :=
      List.rec alt
        (fun d _ prev w ↦ ∑ i : Fin 5, prev (fun j ↦ w j - (if j = i then (d : ℤ) else 0)))
    let chi (a b : Fin 7) : ℤ :=
      coef (part b) (fun i ↦ ((part a)[i.val]?.getD 0 : ℕ) + (4 : ℤ) - i.val)
    let z (b : Fin 7) : ℕ :=
      ∏ d ∈ range 5, (d + 1) ^ ((part b).count (d + 1)) * (((part b).count (d + 1)).factorial)
    let M : Matrix (Fin 7) (Fin 7) ℚ := fun i j ↦
      (Int.cast (R := ℚ) (chi i j)) ^ 2 / (Nat.cast (R := ℚ) (z j))
    let W : Matrix (Fin 7) (Fin 7) ℚ :=
      !![24, 30, 20, 20, 15, 10, 1;
        24, 0, 20, 20, 0, 40, 16;
        0, 30, 20, 20, 15, 10, 25;
        24, 0, 0, 0, 60, 0, 36;
        0, 30, 20, 20, 15, 10, 25;
        24, 0, 20, 20, 0, 40, 16;
        24, 30, 20, 20, 15, 10, 1]
    let rk : Fin 5 → ℕ := ![7, 4, 3, 2, 2]
    (∀ i j : Fin 7, 120 * M i j = W i j) ∧
      (∀ i : Fin 5, (M ^ i.val).rank = rk i) ∧
        M.charpoly =
            Polynomial.X ^ 5 * (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / 6)) ∧
          (6 : ℚ) • M ^ 4 + M ^ 3 = Matrix.of (fun _ _ : Fin 7 ↦ (1 : ℚ)) ∧
            ∀ f : Fin 7 → ℚ,
              ∀ i : Fin 7,
                (((6 : ℚ) • M ^ 4 + M ^ 3).mulVec f) i / 7 = (∑ j : Fin 7, f j) / 7 := by
  intro part alt coef chi z M W rk
  have eq :
    (6 : ℚ) • MetaMathlibExt.M ^ 4 + MetaMathlibExt.M ^ 3 =
      Matrix.of (fun _ _ : Fin 7 ↦ (1 : ℚ)) := by
    have h4 : MetaMathlibExt.M ^ 4 = pw 4 := pwM 4
    have h3 : MetaMathlibExt.M ^ 3 = pw 3 := pwM 3; rw [h4, h3]; decide +kernel
  refine ⟨?_, ranks, cp, eq, ?_⟩
  · change ∀ i j : Fin 7, 120 * MetaMathlibExt.M i j = MetaMathlibExt.W i j; rw [eqM];
    intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro f i;
    change (((6 : ℚ) • MetaMathlibExt.M ^ 4 + MetaMathlibExt.M ^ 3).mulVec f) i / 7 = _;
    rw [eq]; simp [Matrix.mulVec, dotProduct]

end MetaMathlibExt
