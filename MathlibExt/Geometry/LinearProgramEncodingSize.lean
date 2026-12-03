/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LinearProgramEncodingData
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Size

/-!
# Encoding size of a linear program

For the standard equality-form problem with integer data, we form both the total signed entry
size and the measure based on the largest minor, the two vector maxima, and the dimensions.
The measures use the original integer data, not the doubled system of real inequalities.

## References

* Michel X. Goemans, *Linear Programming*, MIT 18.415/6.854 Advanced Algorithms lecture notes,
  October 1994, §11.1, Definitions 6 and 7 (p. LP-19).
  https://www.cs.cmu.edu/afs/cs/user/glmiller/public/Scientific-Computing/F-11/RelatedWork/Goemans-LP-notes.pdf
-/

public section

namespace MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram

open scoped BigOperators Matrix

private theorem size_eq_clog (a : ℕ) : a.size = Nat.clog 2 (a + 1) :=
  eq_of_forall_ge_iff fun k => by
    rw [Nat.size_le, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.succ_le_iff]

/-- **Encoding size of a linear program.** For an integer $m \times n$ matrix $A$ and integer
vectors $b$ and $c$, with $m,n \ge 1$, compute the two sizes of the equality-form problem
$\min\{c^\top x : Ax=b,\ x\ge 0\}$. Each entry $z$ contributes one sign bit plus
$\lceil\log_2(|z|+1)\rceil$ magnitude bits, so zero contributes one bit. The sizes of $A$, $b$,
and $c$ are their entry-size sums, and `inputSize` is the sum of those three sizes.

`detMax` is the maximum absolute determinant over all square submatrices of $A$, including the
order-zero submatrix whose determinant is $1$. `bMax` and `cMax` are the maximum magnitudes of
entries of $b$ and $c$, respectively. `L` adds the signed sizes of those three maxima and $m+n$.
The accompanying real `LinearProgram` maximizes $-c^\top x$ with $Ax\le b$, $-Ax\le-b$, and
$x\ge 0$; the sizes use the original data. Rational inputs may first be cleared of denominators;
this definition takes the integer data, not a rational encoding.

Source: Michel X. Goemans, *Linear Programming*, §11.1, Definitions 6 and 7 (p. LP-19). -/
noncomputable def encodingSizes {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ) : EncodingSizes m n :=
  let sizeA := ∑ i, ∑ j, (1 + (A i j).natAbs.size)
  let sizeB := ∑ i, (1 + (b i).natAbs.size)
  let sizeC := ∑ j, (1 + (c j).natAbs.size)
  let detMax := (Finset.univ : Finset (Fin (min m n + 1))).sup fun k =>
    (Finset.univ : Finset ((Fin k ↪ Fin m) × (Fin k ↪ Fin n))).sup fun (r, s) =>
      (A.submatrix r s).det.natAbs
  let bMax := Finset.univ.sup fun i => (b i).natAbs
  let cMax := Finset.univ.sup fun j => (c j).natAbs
  { program :=
      { A := Matrix.of (Fin.append (fun i j => (A i j : ℝ)) (fun i j => -(A i j : ℝ)))
        b := Fin.append (fun i => (b i : ℝ)) (fun i => -(b i : ℝ))
        c := fun j => -(c j : ℝ) }
    sizeA := sizeA
    sizeB := sizeB
    sizeC := sizeC
    detMax := detMax
    bMax := bMax
    cMax := cMax
    inputSize := sizeA + sizeB + sizeC
    L := (1 + detMax.size) + (1 + bMax.size) + (1 + cMax.size) + m + n }

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ)

/-- **Entry-size sums.** For positive dimensions and integer equality-form data, the three
component sizes sum $1+\lceil\log_2(|z|+1)\rceil$ over their respective entries. -/
theorem encodingSizes_entrySizes :
    let s := encodingSizes hm hn A b c
    s.sizeA = (∑ i, ∑ j, (1 + Nat.clog 2 ((A i j).natAbs + 1))) ∧
    s.sizeB = (∑ i, (1 + Nat.clog 2 ((b i).natAbs + 1))) ∧
    s.sizeC = (∑ j, (1 + Nat.clog 2 ((c j).natAbs + 1))) := by
  simp only [encodingSizes, size_eq_clog, and_self]

/-- **The two size measures.** For positive dimensions and integer equality-form data, the total
size adds the three entry-size sums, and $L$ adds $m+n$ to the signed sizes of the three maxima,
using the ceiling binary logarithm of one plus each maximum. -/
theorem encodingSizes_measures :
    let s := encodingSizes hm hn A b c
    s.inputSize = s.sizeA + s.sizeB + s.sizeC ∧
    s.L = (1 + Nat.clog 2 (s.detMax + 1)) + (1 + Nat.clog 2 (s.bMax + 1)) +
      (1 + Nat.clog 2 (s.cMax + 1)) + m + n := by
  simp only [encodingSizes, size_eq_clog, and_self]

/-- **Bounding the minor maximum.** For positive dimensions and integer equality-form data,
a natural number bounds `detMax` exactly when it bounds the absolute determinant of each
square submatrix, including the empty one. The embeddings choose distinct rows and columns
independently. -/
theorem encodingSizes_detMax_le_iff {d : ℕ} :
    (encodingSizes hm hn A b c).detMax ≤ d ↔
      ∀ (k : Fin (min m n + 1)) (r : Fin k ↪ Fin m) (s : Fin k ↪ Fin n),
        (A.submatrix r s).det.natAbs ≤ d := by
  simp [encodingSizes, Finset.sup_le_iff, Prod.forall]

/-- **Bounding the right-hand-side maximum.** For positive dimensions and integer equality-form
data, a natural number bounds `bMax` exactly when it bounds every right-hand-side magnitude. -/
theorem encodingSizes_bMax_le_iff {d : ℕ} :
    (encodingSizes hm hn A b c).bMax ≤ d ↔ ∀ i, (b i).natAbs ≤ d := by
  simp [encodingSizes, Finset.sup_le_iff]

/-- **Bounding the objective maximum.** For positive dimensions and integer equality-form data,
a natural number bounds `cMax` exactly when it bounds every objective-coefficient magnitude. -/
theorem encodingSizes_cMax_le_iff {d : ℕ} :
    (encodingSizes hm hn A b c).cMax ≤ d ↔ ∀ j, (c j).natAbs ≤ d := by
  simp [encodingSizes, Finset.sup_le_iff]

/-- **Equality-form feasibility.** For positive dimensions and integer equality-form data, a
real vector is feasible in the accompanying inequality program exactly when $Ax=b$ and $x\ge 0$,
where the integer data are cast to the reals. -/
theorem encodingSizes_mem_feasible_iff {x : Fin n → ℝ} :
    x ∈ (encodingSizes hm hn A b c).program.feasible ↔
      (Matrix.of (fun i j => (A i j : ℝ))) *ᵥ x = (fun i => (b i : ℝ)) ∧ 0 ≤ x := by
  rw [LinearProgram.mem_feasible_iff]
  simp only [encodingSizes, Pi.le_def, Fin.forall_fin_add, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib,
    neg_le_neg_iff, funext_iff]
  exact and_congr_left' ⟨fun ⟨hle, hge⟩ i => le_antisymm (hle i) (hge i),
    fun h => ⟨fun i => (h i).le, fun i => (h i).ge⟩⟩

/-- **Negated objective.** For positive dimensions and integer equality-form data, the real
objective of the accompanying inequality program is $-\sum_j c_j x_j$ at every vector $x$. -/
theorem encodingSizes_objective (x : Fin n → ℝ) :
    (encodingSizes hm hn A b c).program.objective x = -∑ j, (c j : ℝ) * x j := by
  simp only [encodingSizes, LinearProgram.objective, dotProduct, neg_mul, Finset.sum_neg_distrib]

end MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram
