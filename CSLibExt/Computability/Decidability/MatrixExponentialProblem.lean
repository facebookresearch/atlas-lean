/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Roots

/-!
# The matrix-exponential problem

An input gives any number of square matrices of a common dimension and a target matrix,
with each entry coded by a minimal polynomial and an open rational isolating interval.
A solution uses one nonnegative real time per input matrix and multiplies the resulting
exponentials in input order. Pairwise commutation of the input matrices is a restriction
on instances, not an assumption on the problem.

## References

* Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell,
  *Solvability of Matrix-Exponential Equations*, LICS 2016, pp. 798–806,
  §1.2, Definition 4 and equation (1), and §2.1 (algebraic-number representation).
  <https://doi.org/10.1145/2933575.2934538>
-/

public section

namespace Cslib.Decidability

open Polynomial Set

/-- **Input code for a real algebraic number.** The data are a rational polynomial and
open rational interval endpoints. A code is valid when the interval isolates a real root
whose monic minimal polynomial is the given polynomial. See Ouaknine, Pouly, Sousa-Pinto
and Worrell, §2.1. -/
structure RealAlgebraicCode where
  /-- Candidate monic minimal polynomial. -/
  polynomial : Polynomial ℚ
  /-- Lower endpoint, excluded. -/
  lower : ℚ
  /-- Upper endpoint, excluded. -/
  upper : ℚ

/-- **Denotation of a real algebraic input code.** The real number `x` is algebraic over `ℚ`,
the polynomial is its minimal polynomial, and `x` is the only real root in the open rational
interval. In particular an interval containing no roots or more than one root does not denote
any number. See Ouaknine, Pouly, Sousa-Pinto and Worrell, §2.1. -/
def RealAlgebraicCode.Denotes (c : RealAlgebraicCode) (x : ℝ) : Prop :=
  IsIntegral ℚ x ∧ c.polynomial = minpoly ℚ x ∧ x ∈ Ioo (c.lower : ℝ) c.upper ∧
    ∀ y ∈ Ioo (c.lower : ℝ) c.upper, aeval y c.polynomial = 0 → y = x

private theorem RealAlgebraicCode.Denotes.eq_of_root {c : RealAlgebraicCode} {x y : ℝ}
    (hx : c.Denotes x) (hy : y ∈ Ioo (c.lower : ℝ) c.upper) (hroot : aeval y c.polynomial = 0) :
    y = x :=
  hx.2.2.2 y hy hroot

/-- **Two distinct roots invalidate a code.** If the open interval contains two distinct real
roots of the candidate polynomial, the code cannot denote any real number. -/
theorem RealAlgebraicCode.not_denotes_of_two_roots {c : RealAlgebraicCode} {x y z : ℝ}
    (hy : y ∈ Ioo (c.lower : ℝ) c.upper) (hz : z ∈ Ioo (c.lower : ℝ) c.upper)
    (hroot_y : aeval y c.polynomial = 0) (hroot_z : aeval z c.polynomial = 0) (hne : y ≠ z) :
    ¬c.Denotes x := by
  intro hx
  exact hne ((hx.eq_of_root hy hroot_y).trans (hx.eq_of_root hz hroot_z).symm)

/-- **Denotations are unique.** Two reals denoted by the same input code are equal. -/
theorem RealAlgebraicCode.Denotes.unique {c : RealAlgebraicCode} {x y : ℝ}
    (hx : c.Denotes x) (hy : c.Denotes y) : x = y :=
  hy.eq_of_root hx.2.2.1 (hx.2.1.symm ▸ minpoly.aeval ℚ x)

/-- **Codes for rational numbers.** A code denotes the real image of a rational `q` exactly
when its polynomial is `X - C q` and its open interval contains `q`. -/
theorem RealAlgebraicCode.denotes_rat_iff (c : RealAlgebraicCode) (q : ℚ) :
    c.Denotes (q : ℝ) ↔ c.polynomial = X - C q ∧ c.lower < q ∧ q < c.upper := by
  have hmin : minpoly ℚ (q : ℝ) = X - C q := minpoly.eq_X_sub_C ℝ q
  constructor
  · intro h
    exact ⟨h.2.1.trans hmin, Rat.cast_lt.mp h.2.2.1.1, Rat.cast_lt.mp h.2.2.1.2⟩
  · rintro ⟨hp, hlo, hhi⟩
    refine ⟨isIntegral_algebraMap, hp.trans hmin.symm, ⟨Rat.cast_lt.mpr hlo, Rat.cast_lt.mpr hhi⟩,
      fun y _ hy ↦ ?_⟩
    simpa [hp, sub_eq_zero] using hy

/-- **Every real algebraic number has an input code.** The monic minimal polynomial of a
real algebraic number has an open rational interval containing that root and no other. -/
theorem RealAlgebraicCode.exists_denotes {x : ℝ} (hx : IsIntegral ℚ x) :
    ∃ c : RealAlgebraicCode, c.Denotes x := by
  let p := minpoly ℚ x
  have hp : p ≠ 0 := (minpoly.monic hx).ne_zero
  let others := p.rootSet ℝ \ {x}
  have hfin : others.Finite := (p.rootSet_finite ℝ).subset sdiff_subset
  have hmem : x ∈ othersᶜ := by simp [others]
  obtain ⟨l, u, ⟨hl, hu⟩, hinterval⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hfin.isClosed.isOpen_compl.mem_nhds hmem)
  obtain ⟨a, hla, hax⟩ := exists_rat_btwn hl
  obtain ⟨b, hxb, hbu⟩ := exists_rat_btwn hu
  refine ⟨⟨p, a, b⟩, hx, rfl, ⟨hax, hxb⟩, fun y hy hroot ↦ ?_⟩
  by_contra hne
  exact (hinterval ⟨hla.trans hy.1, hy.2.trans hbu⟩) ⟨(mem_rootSet_of_ne hp).mpr hroot, hne⟩

variable {n k : ℕ}

private def matrixDenotes (M : Matrix (Fin n) (Fin n) RealAlgebraicCode)
    (R : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, (M i j).Denotes (R i j)

private theorem matrixDenotes_unique {M : Matrix (Fin n) (Fin n) RealAlgebraicCode}
    {R S : Matrix (Fin n) (Fin n) ℝ} (hR : matrixDenotes M R) (hS : matrixDenotes M S) : R = S :=
  Matrix.ext fun i j ↦ (hR i j).unique (hS i j)

/-- **The matrix-exponential problem.** The input consists of `k` square matrices `A i`
and a target `C`, of common dimension `n`, coded entrywise by real algebraic codes. A yes
instance has valid codes and a nonnegative real time `t i` for each matrix such that the
ordered product of `exp (t i • A i)` is `C`, evaluated on the decoded real matrices.
Both `k` and `n` are input parameters. An empty product is the identity, and dimension
zero uses the unique empty matrix. See Ouaknine, Pouly, Sousa-Pinto and Worrell, §1.2,
Definition 4 and equation (1). -/
def MatrixExponentialProblem (A : Fin k → Matrix (Fin n) (Fin n) RealAlgebraicCode)
    (C : Matrix (Fin n) (Fin n) RealAlgebraicCode) : Prop :=
  ∃ (R : Fin k → Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, matrixDenotes (A i) (R i)) ∧ matrixDenotes C S ∧
      ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧
        (List.ofFn fun i ↦ NormedSpace.exp (t i • R i)).prod = S

/-- **Commutative instances of the matrix-exponential problem.** The codes all denote real
numbers, and any two distinct coefficient matrices commute after decoding. No commutation
condition is imposed on the target. See Ouaknine, Pouly, Sousa-Pinto and Worrell, §1.2. -/
def MatrixExponentialCommutative (A : Fin k → Matrix (Fin n) (Fin n) RealAlgebraicCode)
    (C : Matrix (Fin n) (Fin n) RealAlgebraicCode) : Prop :=
  ∃ (R : Fin k → Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, matrixDenotes (A i) (R i)) ∧ matrixDenotes C S ∧ Pairwise (fun i j ↦ Commute (R i) (R j))

/-- **Solvability on decoded inputs.** When all codes denote the indicated real entries,
solving the coded instance is equivalent to solving the ordered equation on those matrices
in nonnegative real times. -/
theorem matrixExponentialProblem_iff_of_denotes
    {A : Fin k → Matrix (Fin n) (Fin n) RealAlgebraicCode}
    {C : Matrix (Fin n) (Fin n) RealAlgebraicCode}
    {R : Fin k → Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j l, (A i j l).Denotes (R i j l)) (hC : ∀ j l, (C j l).Denotes (S j l)) :
    MatrixExponentialProblem A C ↔ ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧
      (List.ofFn fun i ↦ NormedSpace.exp (t i • R i)).prod = S := by
  constructor
  · rintro ⟨R', S', hR', hS', h⟩
    have hr : R' = R := funext fun i ↦ matrixDenotes_unique (hR' i) (hA i)
    have hs : S' = S := matrixDenotes_unique hS' hC
    rwa [hr, hs] at h
  · exact fun h ↦ ⟨R, S, hA, hC, h⟩

/-- **Commutation on decoded inputs.** When the codes denote the indicated real entries,
the instance belongs to the commutative restriction exactly when its decoded coefficient
matrices pairwise commute. -/
theorem matrixExponentialCommutative_iff_of_denotes
    {A : Fin k → Matrix (Fin n) (Fin n) RealAlgebraicCode}
    {C : Matrix (Fin n) (Fin n) RealAlgebraicCode}
    {R : Fin k → Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j l, (A i j l).Denotes (R i j l)) (hC : ∀ j l, (C j l).Denotes (S j l)) :
    MatrixExponentialCommutative A C ↔ Pairwise (fun i j ↦ Commute (R i) (R j)) := by
  constructor
  · rintro ⟨R', S', hR', hS', h⟩
    have hr : R' = R := funext fun i ↦ matrixDenotes_unique (hR' i) (hA i)
    rwa [hr] at h
  · exact fun h ↦ ⟨R, S, hA, hC, h⟩

end Cslib.Decidability
