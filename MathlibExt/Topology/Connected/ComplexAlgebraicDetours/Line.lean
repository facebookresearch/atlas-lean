/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic

/-!
# Polynomial restrictions to the affine line through the endpoints
-/

public noncomputable section
open Set AffineMap
namespace Topology.ComplexAlgebraicDetours

variable {k σ : Type*} [Field k]

/-- **Restriction of a polynomial to a line.** The univariate polynomial $w\mapsto p(x+w(y-x))$,
obtained by substituting $x_i+X(y_i-x_i)$ for each variable. -/
@[expose]
def restrictLine (x y : σ → k) (p : MvPolynomial σ k) : Polynomial k :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p

lemma eval_restrict (x y : σ → k) (w : k) (p : MvPolynomial σ k) :
    (restrictLine x y p).eval w = MvPolynomial.aeval (lineMap x y w) p := by
  change Polynomial.aeval w (MvPolynomial.aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  ext i
  simp [lineMap_apply_module', add_comm]

/-- **A line from a point outside an algebraic set has only finitely many forbidden parameters.**
Let $I$ be a polynomial ideal over a field and $x$ a coordinate tuple outside its common zero
locus. For any tuple $y$, only finitely many parameters $w$ have $x+w(y-x)$ in that locus.
The line may be constant; no finiteness of the system of defining equations is required.

Source: Derived here for the polygonal-connectivity problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
The field and line-restriction formulation are derived. -/
theorem finite_parameters (I : Ideal (MvPolynomial σ k)) {x : σ → k}
    (hx : x ∉ MvPolynomial.zeroLocus k I) (y : σ → k) :
    (lineMap (k := k) x y ⁻¹' MvPolynomial.zeroLocus k I).Finite := by
  simp only [MvPolynomial.mem_zeroLocus_iff, not_forall] at hx
  obtain ⟨p, hp, nonzero⟩ := hx
  have nz : restrictLine x y p ≠ 0 := by
    intro h; have e := eval_restrict x y 0 p; rw [h] at e; exact nonzero (by simpa using e.symm)
  apply (Polynomial.finite_setOfPred_isRoot nz).subset; intro w hw
  change (restrictLine x y p).eval w = 0; rw [eval_restrict]; exact hw p hp

lemma countable_parameters {ι : Type*} [Countable ι] (I : ι → Ideal (MvPolynomial σ k))
    {x : σ → k} (hx : ∀ i, x ∉ MvPolynomial.zeroLocus k (I i)) (y : σ → k) :
    (lineMap (k := k) x y ⁻¹' (⋃ i, MvPolynomial.zeroLocus k (I i))).Countable := by
  rw [preimage_iUnion]; exact countable_iUnion fun i => (finite_parameters (I i) (hx i) y).countable

end Topology.ComplexAlgebraicDetours
