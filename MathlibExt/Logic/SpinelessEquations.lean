/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Simple and spineless equations

A simple equation over a commutative residuated lattice has the product of its variables
on the left and a finite nonempty join of monomials on the right. Its syntax is a finite
set of natural exponent columns. Monoidal substitutions act on the columns by matrix
multiplication over the naturals; equality of columns removes repeated joinands.

Source: N. Galatos and G. St. John, *Most simple extensions of FLₑ are undecidable*, §5,
Definitions 5.2–5.3, DOI: 10.1017/jsl.2021.46.
-/

@[expose] public section

namespace SubstructuralLogic

/-- A simple equation in a positive number of variables. Every variable on the left occurs
in some monomial on the right. The zero vector, when present, represents the unit monomial. -/
structure SimpleEquation (n : ℕ) where
  positive : 0 < n
  rhs : Finset (Fin n → ℕ)
  nonempty : rhs.Nonempty
  occurs (i : Fin n) : ∃ d ∈ rhs, d i ≠ 0

namespace SimpleEquation

variable {n k : ℕ}

/-- Interpretation in the commutative monoid and finite-join reduct. In particular this
interprets the equation in any commutative residuated lattice without requiring a bottom. -/
def Holds {R : Type*} [CommMonoid R] [SemilatticeSup R] (E : SimpleEquation n) : Prop :=
  ∀ x : Fin n → R, (∏ i, x i) ≤ E.rhs.sup' E.nonempty fun d ↦ ∏ i, x i ^ d i

/-- A spinal basic equation has positive left exponents, and its left column is not a joinand.
The nonzero right columns can be listed with one positive pivot per coordinate, and zeros
below the pivot; a separate unit joinand is optional. -/
def Spinal (f : Fin k → ℕ) (V : Finset (Fin k → ℕ)) : Prop :=
  0 < k ∧ (∀ j, 0 < f j) ∧ f ∉ V ∧ ∃ spine : Fin k → Fin k → ℕ,
    (∀ i, 0 < spine i i) ∧ (∀ i j, i < j → spine i j = 0) ∧
      V.erase 0 = Finset.univ.image spine

/-- A simple equation is prespinal when replacing its variables by monomials gives a spinal
basic equation. Each matrix column is the exponent vector of one replacement monomial. -/
def Prespinal (E : SimpleEquation n) : Prop :=
  ∃ (k : ℕ) (σ : Matrix (Fin k) (Fin n) ℕ), Spinal (σ.mulVec 1) (E.rhs.image σ.mulVec)

/-- Spineless equations admit no monoidal substitution with spinal image. -/
def Spineless (E : SimpleEquation n) : Prop := ¬ E.Prespinal

/-- A substitution into one variable is expansive when the left exponent is positive and
every right exponent is strictly larger. The finite join is nonempty by construction. -/
def Expansive (E : SimpleEquation n) : Prop :=
  ∃ σ : Matrix (Fin 1) (Fin n) ℕ, 0 < σ.mulVec 1 0 ∧ ∀ d ∈ E.rhs, σ.mulVec 1 0 < σ.mulVec d 0

/-- If the product on the left already occurs as a joinand, the inequality holds everywhere. -/
theorem holds_of_one_mem {R : Type*} [CommMonoid R] [SemilatticeSup R] (E : SimpleEquation n)
    (h : (1 : Fin n → ℕ) ∈ E.rhs) : E.Holds (R := R) := by
  intro x
  simpa using Finset.le_sup' (fun d : Fin n → ℕ ↦ ∏ i, x i ^ d i) h

/-- A trivial simple equation is spineless: every substitution keeps its left monomial among
the right joinands. -/
theorem spineless_of_one_mem (E : SimpleEquation n) (h : (1 : Fin n → ℕ) ∈ E.rhs) :
    E.Spineless := by
  rintro ⟨k, σ, _, _, hnot, _⟩
  exact hnot (Finset.mem_image_of_mem σ.mulVec h)

/-- The identity substitution witnesses that every spinal simple equation is prespinal. -/
theorem prespinal_of_spinal (E : SimpleEquation n) (h : Spinal 1 E.rhs) : E.Prespinal := by
  refine ⟨n, 1, ?_⟩
  have hid : (1 : Matrix (Fin n) (Fin n) ℕ).mulVec = id := funext Matrix.one_mulVec
  simpa [hid] using h

end SimpleEquation
end SubstructuralLogic
