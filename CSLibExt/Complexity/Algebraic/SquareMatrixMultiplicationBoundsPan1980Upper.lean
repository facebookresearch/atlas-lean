/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.Complexity.Algebraic.BilinearRecursionSize

/-!
# Pan's bound on the square matrix multiplication exponent

`pan1980Upper` proves that for every field $F$ the square matrix multiplication exponent
$\omega(F)$ of the arithmetic-circuit model satisfies $\omega(F) \le \log_{48} 47216$, Pan's 1980
bound [P1980].

The proof passes through a smaller exponent. Away from characteristic two, Smirnov's
decomposition of $3 \times 3$ by $3 \times 6$ matrix multiplication into $40$ rank-one terms
[S2013], whose coefficients lie in $\mathbb{Z}[1/2]$, is rotated cyclically and multiplied by
Kronecker products into a decomposition of $54 \times 54$ matrix multiplication into $40^3$
terms. In characteristic two, a decomposition of $4 \times 4$ matrix multiplication into $47$
terms over the field with two elements [F2022] applies. Both identities are checked over the
integers by kernel evaluation, and the circuit recursion of
`squareMatrixMultiplicationCircuitExponent_le_logb` then gives
$\omega(F) \le \log_{54} 64000 < 25/9$ and $\omega(F) \le \log_4 47 < 25/9$, while
$25/9 < \log_{48} 47216$.

* [P1980] V. Ya. Pan, *New fast algorithms for matrix operations*, SIAM J. Comput. 9 (1980).
* [S2013] A. V. Smirnov, *The bilinear complexity and practical algorithms for matrix
  multiplication*, Comput. Math. Math. Phys. 53 (2013).
* [F2022] A. Fawzi et al., *Discovering faster matrix multiplication algorithms with
  reinforcement learning*, Nature 610 (2022).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic MatrixMultiplicationExponent

universe u

variable {F : Type u} [Field F]

/-- Rank bounds survive the cyclic rotation `⟨m, n, p⟩ ↦ ⟨n, p, m⟩` of the trace form. -/
private theorem rank_rotate {m n p r : ℕ}
    (h : HasTrilinearRankAtMost (matrixMultiplicationTensor F m n p) r) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F n p m) r := by
  obtain ⟨terms, hlen, heval⟩ := h
  refine ⟨terms.map fun t => ⟨t.middle, t.right, t.left⟩, by simpa using hlen, fun b c a => ?_⟩
  have hT : matrixMultiplicationTensor F n p m b c a =
      matrixMultiplicationTensor F m n p a b c := by
    simp only [matrixMultiplicationTensor]
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [hT, heval a b c, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, RankOneTrilinearTerm.eval]
  ring

/-- The first component of an index of `Fin (a * b)`. -/
private def lo {a b : ℕ} (x : Fin (a * b)) : Fin a := (finProdFinEquiv.symm x).1

/-- The second component of an index of `Fin (a * b)`. -/
private def hi {a b : ℕ} (x : Fin (a * b)) : Fin b := (finProdFinEquiv.symm x).2

private theorem fin_mul_eq_iff {a b : ℕ} (x y : Fin (a * b)) :
    x = y ↔ lo x = lo y ∧ hi x = hi y := by
  rw [lo, hi, lo, hi, ← Prod.ext_iff, finProdFinEquiv.symm.injective.eq_iff]

/-- The Kronecker product of two rank-one terms. -/
private def kronTerm {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (s : RankOneTrilinearTerm F (MatrixCoordinate m₁ n₁) (MatrixCoordinate n₁ p₁)
      (MatrixCoordinate p₁ m₁))
    (t : RankOneTrilinearTerm F (MatrixCoordinate m₂ n₂) (MatrixCoordinate n₂ p₂)
      (MatrixCoordinate p₂ m₂)) :
    RankOneTrilinearTerm F (MatrixCoordinate (m₁ * m₂) (n₁ * n₂))
      (MatrixCoordinate (n₁ * n₂) (p₁ * p₂)) (MatrixCoordinate (p₁ * p₂) (m₁ * m₂)) where
  left a := s.left (lo a.1, lo a.2) * t.left (hi a.1, hi a.2)
  middle b := s.middle (lo b.1, lo b.2) * t.middle (hi b.1, hi b.2)
  right c := s.right (lo c.1, lo c.2) * t.right (hi c.1, hi c.2)

private theorem tensor_mul {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (a : MatrixCoordinate (m₁ * m₂) (n₁ * n₂)) (b : MatrixCoordinate (n₁ * n₂) (p₁ * p₂))
    (c : MatrixCoordinate (p₁ * p₂) (m₁ * m₂)) :
    matrixMultiplicationTensor F (m₁ * m₂) (n₁ * n₂) (p₁ * p₂) a b c =
      matrixMultiplicationTensor F m₁ n₁ p₁ (lo a.1, lo a.2) (lo b.1, lo b.2) (lo c.1, lo c.2) *
        matrixMultiplicationTensor F m₂ n₂ p₂ (hi a.1, hi a.2) (hi b.1, hi b.2)
          (hi c.1, hi c.2) := by
  simp only [matrixMultiplicationTensor, fin_mul_eq_iff a.2 b.1, fin_mul_eq_iff b.2 c.1,
    fin_mul_eq_iff c.2 a.1]
  split_ifs <;> simp_all

/-- Rank bounds multiply under the Kronecker product of matrix multiplication tensors. -/
private theorem rank_kron {m₁ n₁ p₁ m₂ n₂ p₂ r₁ r₂ : ℕ}
    (h₁ : HasTrilinearRankAtMost (matrixMultiplicationTensor F m₁ n₁ p₁) r₁)
    (h₂ : HasTrilinearRankAtMost (matrixMultiplicationTensor F m₂ n₂ p₂) r₂) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F (m₁ * m₂) (n₁ * n₂) (p₁ * p₂))
      (r₁ * r₂) := by
  obtain ⟨T₁, hl₁, he₁⟩ := h₁
  obtain ⟨T₂, hl₂, he₂⟩ := h₂
  refine ⟨T₁.flatMap fun s => T₂.map (kronTerm s), ?_, fun a b c => ?_⟩
  · have hlen : (T₁.flatMap fun s => T₂.map (kronTerm s)).length = T₁.length * T₂.length := by
      clear he₁ hl₁
      induction T₁ with
      | nil => simp
      | cons s T ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
          List.length_cons]
        ring
    rw [hlen]
    exact Nat.mul_le_mul hl₁ hl₂
  · rw [tensor_mul, he₁, he₂]
    clear he₁ hl₁
    induction T₁ with
    | nil => simp
    | cons s T ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih, add_mul, List.map_map]
      congr 1
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, kronTerm, RankOneTrilinearTerm.eval]
      ring

/-- A decomposition with integer coefficients, one triple of flattened factor matrices per
term. -/
private abbrev Scheme := List (List ℤ × List ℤ × List ℤ)

/-- The rank-one term over `F` of one triple of a scheme, with the last factor scaled by `σ`. -/
private def schemeTerm {m n p : ℕ} (σ : F) (d : List ℤ × List ℤ × List ℤ) :
    RankOneTrilinearTerm F (MatrixCoordinate m n) (MatrixCoordinate n p)
      (MatrixCoordinate p m) where
  left a := (d.1.getD (a.1 * n + a.2) 0 : F)
  middle b := (d.2.1.getD (b.1 * p + b.2) 0 : F)
  right c := σ * (d.2.2.getD (c.1 * m + c.2) 0 : F)

/-- The integer coefficient of a scheme at one entry of the trace form. -/
private def schemeSum (m n p : ℕ) (S : Scheme) (i j j' k k' i' : ℕ) : ℤ :=
  (S.map fun d => d.1.getD (i * n + j) 0 * d.2.1.getD (j' * p + k) 0 *
    d.2.2.getD (k' * m + i') 0).sum

private theorem schemeTerm_sum {m n p : ℕ} (σ : F) (S : Scheme)
    (a : MatrixCoordinate m n) (b : MatrixCoordinate n p) (c : MatrixCoordinate p m) :
    ((S.map (schemeTerm σ)).map fun t => t.eval a b c).sum =
      σ * (schemeSum m n p S a.1 a.2 b.1 b.2 c.1 c.2 : F) := by
  induction S with
  | nil => simp [schemeSum]
  | cons d S ih =>
    simp only [schemeSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    simp only [schemeTerm, RankOneTrilinearTerm.eval]
    ring

/-- Terms 1 to 10 of Smirnov's decomposition of `⟨3, 3, 6⟩`. -/
private def smirnov₁ : Scheme := [
    ([1, 0, -1, 0, 1, -1, -1, 1, 0],
        [0, 0, -1, -1, -8, 0, 0, 1, 0, 0, 8, -1, -8, -1, 0, 1, 0, 0],
        [1, 1, 0, 0, 8, 0, -8, 0, 8, -8, 0, 0, 0, 0, 1, 0, -8, -8]),
    ([1, 0, 1, 0, 1, -1, -1, -1, 0],
        [0, 0, -1, 1, 8, 0, 0, -1, 0, 0, 8, -1, -8, 1, 0, 1, 0, 0],
        [-1, 1, 0, 0, -8, 0, -8, 0, 8, 8, 0, 0, 0, 0, -1, 0, -8, 8]),
    ([1, 0, 1, 0, 1, 1, 1, -1, 0],
        [0, 0, -1, -1, 8, 0, 0, 1, 0, 0, -8, -1, -8, 1, 0, -1, 0, 0],
        [-1, -1, 0, 0, 8, 0, -8, 0, -8, -8, 0, 0, 0, 0, 1, 0, -8, 8]),
    ([1, 0, -1, 0, 1, 1, 1, 1, 0],
        [0, 0, 1, -1, 8, 0, 0, 1, 0, 0, 8, 1, 8, 1, 0, 1, 0, 0],
        [-1, 1, 0, 0, 8, 0, 8, 0, 8, -8, 0, 0, 0, 0, 1, 0, 8, 8]),
    ([-1, 0, -1, 0, 1, -1, 1, 1, 0],
        [-8, 0, 1, 0, 0, -1, -8, 1, 0, 1, 0, 0, 0, -1, 0, 0, 8, -1],
        [0, 0, -1, 0, 8, 0, -8, 0, 8, 0, 8, 8, -1, -1, 0, 8, 0, 0]),
    ([-1, 0, -1, 0, 1, 1, -1, 1, 0],
        [-8, 0, 1, 0, 0, 1, 8, -1, 0, 1, 0, 0, 0, -1, 0, 0, 8, 1],
        [0, 0, 1, 0, -8, 0, -8, 0, -8, 0, 8, 8, -1, 1, 0, -8, 0, 0]),
    ([-1, 0, 1, 0, 1, -1, 1, -1, 0],
        [-8, 0, -1, 0, 0, -1, 8, 1, 0, -1, 0, 0, 0, -1, 0, 0, -8, 1],
        [0, 0, -1, 0, 8, 0, 8, 0, -8, 0, -8, 8, -1, 1, 0, 8, 0, 0]),
    ([-1, 0, 1, 0, 1, 1, -1, -1, 0],
        [8, 0, 1, 0, 0, -1, 8, 1, 0, 1, 0, 0, 0, 1, 0, 0, 8, 1],
        [0, 0, -1, 0, 8, 0, -8, 0, -8, 0, 8, -8, 1, 1, 0, 8, 0, 0]),
    ([-1, 0, 1, 0, 1, -1, -1, 1, 0],
        [-8, -1, 0, 1, 0, 0, 8, 0, 1, 0, 0, 1, 0, 0, -1, -1, -8, 0],
        [0, 0, 1, 8, 0, 8, 0, 8, 0, -8, 0, 0, -1, 1, 0, 0, 8, 8]),
    ([-1, 0, -1, 0, 1, 1, 1, -1, 0],
        [-8, 1, 0, -1, 0, 0, 8, 0, -1, 0, 0, -1, 0, 0, -1, -1, 8, 0],
        [0, 0, -1, -8, 0, 8, 0, -8, 0, 8, 0, 0, -1, 1, 0, 0, -8, 8])]

/-- Terms 11 to 20 of Smirnov's decomposition of `⟨3, 3, 6⟩`. -/
private def smirnov₂ : Scheme := [
    ([1, 0, 1, 0, -1, 1, 1, 1, 0],
        [-8, 1, 0, 1, 0, 0, -8, 0, 1, 0, 0, -1, 0, 0, -1, 1, 8, 0],
        [0, 0, -1, 8, 0, 8, 0, -8, 0, 8, 0, 0, 1, 1, 0, 0, 8, -8]),
    ([-1, 0, 1, 0, 1, 1, 1, 1, 0],
        [8, 1, 0, 1, 0, 0, 8, 0, 1, 0, 0, -1, 0, 0, 1, -1, 8, 0],
        [0, 0, 1, -8, 0, 8, 0, 8, 0, -8, 0, 0, 1, 1, 0, 0, -8, -8]),
    ([1, 0, 1, 0, 1, 1, -1, 1, 0],
        [0, -1, 0, 0, 8, 1, 0, 0, 1, 1, -8, 0, -8, 0, 1, 0, 0, 1],
        [-1, -1, 0, -8, 0, 8, 0, 8, 0, 0, 8, 8, 0, 0, -1, 8, 0, 0]),
    ([1, 0, 1, 0, 1, -1, 1, 1, 0],
        [0, 1, 0, 0, -8, 1, 0, 0, 1, -1, -8, 0, 8, 0, -1, 0, 0, 1],
        [1, -1, 0, 8, 0, 8, 0, 8, 0, 0, -8, -8, 0, 0, -1, 8, 0, 0]),
    ([-1, 0, 1, 0, -1, -1, 1, 1, 0],
        [0, -1, 0, 0, -8, -1, 0, 0, -1, 1, -8, 0, -8, 0, -1, 0, 0, 1],
        [-1, 1, 0, 8, 0, -8, 0, 8, 0, 0, -8, 8, 0, 0, -1, 8, 0, 0]),
    ([-1, 0, 1, 0, -1, 1, -1, 1, 0],
        [0, -1, 0, 0, -8, 1, 0, 0, 1, 1, 8, 0, -8, 0, -1, 0, 0, -1],
        [-1, -1, 0, 8, 0, 8, 0, -8, 0, 0, -8, 8, 0, 0, 1, -8, 0, 0]),
    ([1, 0, 1, 0, 0, 0, -1, 0, -1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, -8, 1, 1, 1, -8, 1],
        [0, 0, 1, 8, 0, -8, 8, 0, -8, 0, -8, -8, 0, 0, 1, 0, 8, -8]),
    ([-1, 0, -1, 0, 0, 0, -1, 0, -1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, 8, -1, -1, 1, 8, 1],
        [0, 0, -1, 8, 0, 8, 8, 0, 8, 0, -8, -8, 0, 0, -1, 0, 8, -8]),
    ([1, 0, -1, 0, 0, 0, 1, 0, -1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, -8, -1, -1, -1, -8, -1],
        [0, 0, 1, 8, 0, 8, 8, 0, 8, 0, -8, 8, 0, 0, 1, 0, 8, 8]),
    ([1, 0, -1, 0, 0, 0, -1, 0, 1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, 8, 1, 1, -1, 8, -1],
        [0, 0, 1, -8, 0, 8, -8, 0, 8, 0, 8, -8, 0, 0, 1, 0, -8, -8])]

/-- Terms 21 to 30 of Smirnov's decomposition of `⟨3, 3, 6⟩`. -/
private def smirnov₃ : Scheme := [
    ([1, 1, 0, 0, 0, 0, -1, -1, 0],
        [-8, 0, 0, 0, -8, 0, -8, 1, -1, 1, -8, 1, 0, -1, -1, 0, 0, 0],
        [-1, 1, 0, 8, 0, -8, -8, 0, 8, 8, 0, 0, -1, -1, 0, 8, 0, 0]),
    ([1, -1, 0, 0, 0, 0, 1, -1, 0],
        [-8, 0, 0, 0, -8, 0, 8, -1, 1, 1, 8, 1, 0, -1, -1, 0, 0, 0],
        [-1, -1, 0, 8, 0, 8, -8, 0, -8, -8, 0, 0, -1, 1, 0, -8, 0, 0]),
    ([1, 1, 0, 0, 0, 0, 1, 1, 0],
        [-8, 0, 0, 0, -8, 0, -8, -1, 1, -1, -8, -1, 0, -1, -1, 0, 0, 0],
        [-1, 1, 0, -8, 0, -8, 8, 0, 8, -8, 0, 0, -1, -1, 0, -8, 0, 0]),
    ([-1, 1, 0, 0, 0, 0, 1, -1, 0],
        [8, 0, 0, 0, 8, 0, -8, -1, 1, 1, -8, 1, 0, 1, 1, 0, 0, 0],
        [-1, -1, 0, -8, 0, 8, 8, 0, -8, 8, 0, 0, -1, 1, 0, 8, 0, 0]),
    ([0, 0, 0, -1, -1, 0, -1, -1, 0],
        [-8, -1, 1, -1, 8, -1, -8, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, -1],
        [-1, 1, 0, 0, 8, 0, 0, -8, 0, 0, 8, 8, -1, -1, 0, 0, 8, 8]),
    ([0, 0, 0, -1, 1, 0, -1, 1, 0],
        [-8, -1, 1, 1, 8, 1, 8, 0, 0, 0, -8, 0, 0, 0, 0, -1, 0, 1],
        [1, 1, 0, 0, 8, 0, 0, -8, 0, 0, -8, -8, 1, -1, 0, 0, -8, -8]),
    ([0, 0, 0, -1, 1, 0, 1, -1, 0],
        [-8, 1, -1, -1, 8, -1, 8, 0, 0, 0, -8, 0, 0, 0, 0, -1, 0, 1],
        [1, 1, 0, 0, -8, 0, 0, 8, 0, 0, 8, -8, 1, -1, 0, 0, 8, -8]),
    ([0, 0, 0, -1, -1, 0, 1, 1, 0],
        [8, -1, 1, -1, -8, -1, 8, 0, 0, 0, -8, 0, 0, 0, 0, -1, 0, 1],
        [1, -1, 0, 0, 8, 0, 0, -8, 0, 0, 8, -8, 1, 1, 0, 0, 8, -8]),
    ([0, 0, 0, 0, -1, 1, 0, -1, 1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, 8, 1, -1, -1, -8, 1],
        [0, 0, 1, 8, 0, 8, 8, 0, -8, 0, -8, -8, 0, 0, -1, 0, 8, 8]),
    ([0, 0, 0, 0, -1, -1, 0, -1, -1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, -8, -1, 1, -1, 8, 1],
        [0, 0, 1, -8, 0, 8, -8, 0, -8, 0, 8, 8, 0, 0, -1, 0, -8, -8])]

/-- Terms 31 to 40 of Smirnov's decomposition of `⟨3, 3, 6⟩`. -/
private def smirnov₄ : Scheme := [
    ([0, 0, 0, 0, -1, -1, 0, 1, 1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, 8, -1, 1, 1, -8, -1],
        [0, 0, 1, 8, 0, -8, 8, 0, 8, 0, -8, 8, 0, 0, -1, 0, 8, -8]),
    ([0, 0, 0, 0, 1, -1, 0, -1, 1],
        [0, 0, 0, 1, 0, 1, 0, -1, 1, 0, 0, 0, -8, 1, -1, 1, 8, -1],
        [0, 0, -1, 8, 0, 8, 8, 0, -8, 0, -8, 8, 0, 0, 1, 0, 8, -8]),
    ([0, 1, 1, 0, 1, 1, 0, 0, 0],
        [8, 0, 0, 0, 8, 0, 8, 1, 1, 1, -8, -1, 0, 1, 1, 0, 0, 0],
        [1, 1, 0, 8, 0, -8, 8, 0, 8, 8, 0, 0, -1, -1, 0, -8, 0, 0]),
    ([0, -1, 1, 0, 1, -1, 0, 0, 0],
        [-8, 0, 0, 0, -8, 0, 8, 1, 1, -1, -8, 1, 0, -1, -1, 0, 0, 0],
        [-1, 1, 0, -8, 0, -8, -8, 0, 8, 8, 0, 0, 1, -1, 0, -8, 0, 0]),
    ([0, 1, -1, 0, 1, -1, 0, 0, 0],
        [-8, 0, 0, 0, -8, 0, -8, 1, 1, 1, 8, -1, 0, -1, -1, 0, 0, 0],
        [-1, -1, 0, 8, 0, 8, 8, 0, -8, 8, 0, 0, 1, 1, 0, -8, 0, 0]),
    ([0, -1, -1, 0, 1, 1, 0, 0, 0],
        [8, 0, 0, 0, 8, 0, -8, 1, 1, -1, 8, 1, 0, 1, 1, 0, 0, 0],
        [1, -1, 0, -8, 0, 8, -8, 0, -8, 8, 0, 0, -1, 1, 0, -8, 0, 0]),
    ([-1, 0, 1, 1, 0, -1, 0, 0, 0],
        [8, 1, 1, -1, 8, 1, -8, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, -1],
        [-1, 1, 0, 0, 8, 0, 0, 8, 0, 0, -8, 8, -1, 1, 0, 0, 8, 8]),
    ([-1, 0, -1, -1, 0, -1, 0, 0, 0],
        [8, -1, -1, -1, 8, 1, 8, 0, 0, 0, -8, 0, 0, 0, 0, -1, 0, 1],
        [-1, -1, 0, 0, 8, 0, 0, 8, 0, 0, 8, 8, -1, -1, 0, 0, -8, 8]),
    ([1, 0, -1, 1, 0, -1, 0, 0, 0],
        [8, 1, 1, 1, 8, -1, 8, 0, 0, 0, -8, 0, 0, 0, 0, -1, 0, 1],
        [1, 1, 0, 0, 8, 0, 0, 8, 0, 0, 8, -8, 1, 1, 0, 0, -8, -8]),
    ([-1, 0, -1, 1, 0, 1, 0, 0, 0],
        [-8, 1, 1, -1, -8, 1, 8, 0, 0, 0, -8, 0, 0, 0, 0, -1, 0, 1],
        [1, -1, 0, 0, 8, 0, 0, 8, 0, 0, -8, -8, 1, -1, 0, 0, 8, -8])]

/-- Smirnov's decomposition of `⟨3, 3, 6⟩`, with the middle and last factors scaled by `8`. -/
private def smirnov : Scheme := smirnov₁ ++ smirnov₂ ++ smirnov₃ ++ smirnov₄

private theorem smirnov_check : ∀ i : Fin 3, ∀ j : Fin 3, ∀ j' : Fin 3, ∀ k : Fin 6,
    ∀ k' : Fin 6, ∀ i' : Fin 3,
      schemeSum 3 3 6 smirnov i j j' k k' i' = if j = j' ∧ k = k' ∧ i' = i then 64 else 0 := by
  decide +kernel

/-- A decomposition of `⟨4, 4, 4⟩` into `47` terms over the field with two elements. -/
private def binary : Scheme := [
      ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
      ([0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
      ([1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
      ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
        [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
        [1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0],
        [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
      ([1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
        [0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0],
        [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0]),
      ([1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
        [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
        [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1],
        [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]),
      ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]),
      ([0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0],
        [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
      ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1],
        [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1]),
      ([0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]),
      ([0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1],
        [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0]),
      ([0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]),
      ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]),
      ([0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]),
      ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
      ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
      ([0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0]),
      ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0],
        [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]),
      ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]),
      ([0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
      ([0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0])]

private theorem binary_check : ∀ i : Fin 4, ∀ j : Fin 4, ∀ j' : Fin 4, ∀ k : Fin 4,
    ∀ k' : Fin 4, ∀ i' : Fin 4,
      schemeSum 4 4 4 binary i j j' k k' i' % 2 = if j = j' ∧ k = k' ∧ i' = i then 1 else 0 := by
  decide +kernel

private theorem smirnov_rank (h2 : (2 : F) ≠ 0) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F 3 3 6) 40 := by
  refine ⟨smirnov.map (schemeTerm (64⁻¹ : F)),
    by simp [smirnov, smirnov₁, smirnov₂, smirnov₃, smirnov₄], fun a b c => ?_⟩
  rw [schemeTerm_sum, smirnov_check a.1 a.2 b.1 b.2 c.1 c.2]
  have h64 : (64 : F) ≠ 0 := by
    have h : (64 : F) = 2 ^ 6 := by norm_num
    rw [h]
    exact pow_ne_zero _ h2
  simp only [matrixMultiplicationTensor]
  split_ifs <;> simp [h64]

private theorem binary_rank (h2 : (2 : F) = 0) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F 4 4 4) 47 := by
  refine ⟨binary.map (schemeTerm 1), by simp [binary], fun a b c => ?_⟩
  rw [schemeTerm_sum, one_mul]
  have key := binary_check a.1 a.2 b.1 b.2 c.1 c.2
  have hz (z : ℤ) : (z : F) = ((z % 2 : ℤ) : F) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv z 2]
    push_cast
    rw [h2, zero_mul, add_zero]
  rw [hz, key]
  simp only [matrixMultiplicationTensor]
  split_ifs <;> simp

private theorem smirnov_square (h2 : (2 : F) ≠ 0) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F 54) 64000 :=
  rank_kron (rank_kron (smirnov_rank h2) (rank_rotate (smirnov_rank h2)))
    (rank_rotate (rank_rotate (smirnov_rank h2)))

/-- `log_q r ≤ 25 / 9` from the integer comparison `r ^ 9 ≤ q ^ 25`. -/
private theorem logb_le_of_pow_le {q r : ℕ} (hq : 1 < q) (hr : 0 < r) (h : r ^ 9 ≤ q ^ 25) :
    Real.logb q r ≤ 25 / 9 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < (r : ℝ) ^ 9 := by positivity
  have hle := Real.log_le_log hr' (by exact_mod_cast h : (r : ℝ) ^ 9 ≤ (q : ℝ) ^ 25)
  rw [Real.log_pow, Real.log_pow] at hle
  rw [Real.logb, div_le_iff₀ (Real.log_pos hq')]
  push_cast at hle
  linarith

/-- **Pan's 1980 bound on the matrix multiplication exponent.** For every field $F$, the square
matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le \log_{48} 47216$.

Source: C15a [P1980], Pan's `log₄₈ 47216` bound. -/
public theorem pan1980Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal (Real.log 47216 / Real.log 48) := by
  intro F _
  have target : (25 / 9 : ℝ) ≤ Real.log 47216 / Real.log 48 := by
    have hle := Real.log_le_log (by norm_num) (by norm_num : (48 : ℝ) ^ 25 ≤ 47216 ^ 9)
    rw [Real.log_pow, Real.log_pow] at hle
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    push_cast at hle
    linarith
  by_cases h2 : (2 : F) = 0
  · refine (squareMatrixMultiplicationCircuitExponent_le_logb (q := 4) (r := 47) (by norm_num)
      (by norm_num) (binary_rank h2)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (logb_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)).trans target
  · refine (squareMatrixMultiplicationCircuitExponent_le_logb (q := 54) (r := 64000)
      (by norm_num) (by norm_num) (smirnov_square h2)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (logb_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)).trans target

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
