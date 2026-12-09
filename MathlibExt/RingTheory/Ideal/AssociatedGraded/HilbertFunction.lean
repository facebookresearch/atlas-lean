/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import MathlibExt.RingTheory.Ideal.AdicOrder
public import MathlibExt.RingTheory.Ideal.AssociatedGraded.Basic

/-!
# Associated-graded piece ranks and residue-field Hilbert functions

In a Noetherian ring, every associated-graded piece of an ideal is finite
over the degree-zero quotient. For an arbitrary ideal, its piece finrank
is the natural-number rank over that quotient ring. At a maximal ideal,
the quotient is a field and these ranks give the graded-piece Hilbert
function. Krull separation supplies a nonzero initial form for every
nonzero element at a proper ideal in a Noetherian local ring.

## Main declarations

* `Ideal.associatedGradedPiece_finite`
* `Ideal.associatedGradedPieceFinrank`
* `Ideal.associatedGradedHilbertFunction`
* `Ideal.exists_initialForm_ne_zero_of_ne_zero`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ideal

universe u

variable {R : Type u} [CommRing R]

/-- In a Noetherian ring, every associated-graded piece is finite over the
degree-zero quotient. -/
theorem associatedGradedPiece_finite [IsNoetherianRing R]
    (I : Ideal R) (n : ℕ) :
    Module.Finite (R ⧸ I) (I.adicGradedPiece n) := by
  infer_instance

/-- For any ideal I and n : ℕ, the finrank of the homogeneous piece
Iⁿ/Iⁿ⁺¹ over R/I. No maximality or finite-generation hypothesis is needed. -/
def associatedGradedPieceFinrank (I : Ideal R) (n : ℕ) : ℕ :=
  Module.finrank (R ⧸ I) (I.adicGradedPiece n)

/-- For a maximal ideal I, the residue-field finrank of Iⁿ/Iⁿ⁺¹ over R/I.
If R is Noetherian, this is the finite vector-space dimension of the piece. -/
def associatedGradedHilbertFunction
    (I : Ideal R) [I.IsMaximal] (n : ℕ) : ℕ :=
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  Module.finrank (R ⧸ I) (I.adicGradedPiece n)

/-- Krull separation supplies a nonzero initial form for every supplied
nonzero element with respect to a proper ideal in a Noetherian local ring. -/
theorem exists_initialForm_ne_zero_of_ne_zero
    [IsNoetherianRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≠ ⊤) {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (hxn : x ∈ I ^ n),
      I.adicSymbol n ⟨x, hxn⟩ ≠ 0 := by
  obtain ⟨n, hxn, hnext⟩ :=
    Ideal.exists_mem_pow_notMem_pow_succ_of_ne_zero I hI hx
  refine ⟨n, hxn, ?_⟩
  rw [ne_eq, adicSymbol_eq_zero_iff]
  exact hnext

end Ideal
