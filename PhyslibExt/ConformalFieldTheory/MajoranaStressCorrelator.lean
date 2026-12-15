/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Majorana vacuum stress correlator from point splitting

A signed Gaussian vacuum calculation with explicit complex derivative contractions.

## i. Overview

We use the chiral normalization `⟨χ(z)χ(w)⟩ = 1/(z-w)` and `T = -(1/2) :χ∂χ:`.
The two insertion types distinguish the field and its derivative. A signed Gaussian
vacuum on finite insertion words will supply the fermionic Wick signs. The target is the
simultaneous point-splitting limit `⟨T(z)T(w)⟩ = 1/(4(z-w)⁴)` at distinct points.
This is a formal linear vacuum model; a Hilbert representation and the full operator OPE
are separate constructions.

## ii. Key results

The development will check the actual complex derivatives of the kernel, the cancellation
of internal stress pairings, and the simultaneous coincidence limit.

## iii. Table of contents

- A. Field insertions and their contraction.
- B. Signed Gaussian moments and point splitting.
- C. The Majorana stress coincidence limit.

## iv. References

- [P. Ginsparg, *Applied Conformal Field Theory*
  (§3.1, (3.1), p. 27; §3.2, p. 30)][ginsparg1988appliedcft].

Ginsparg uses the contraction `-1/(z-w)` and `T = (1/2) :ψ∂ψ:`. Our scalar change
`χ = iψ` gives the stated equivalent normalization. Related-source comparison credits
Fedor K. Popov and Leonardo Rastelli's LeanVOA project, the TauCeti contributors' CAR and
Pfaffian work, and Joseph Tooby-Smith's Physlib Wick algebra. No code from those projects
is copied here.
-/

@[expose] public section

namespace ConformalFieldTheory.Majorana

open Filter
open scoped Topology

/-! ## A. Field insertions and their contraction -/

/-- The field `χ(z)` or its first derivative `∂χ(z)`. -/
inductive Insertion where
  | field (z : ℂ)
  | derivative (z : ℂ)

/-- The normalized chiral fermion contraction, totalized at coincident points. -/
noncomputable def fermionContraction (z w : ℂ) : ℂ := (z - w)⁻¹

/-- Contractions of the field and derivative insertion types. -/
noncomputable def insertionContraction : Insertion → Insertion → ℂ
  | .field z, .field w => fermionContraction z w
  | .field z, .derivative w => ((z - w) ^ 2)⁻¹
  | .derivative z, .field w => -((z - w) ^ 2)⁻¹
  | .derivative z, .derivative w => -2 / (z - w) ^ 3

end ConformalFieldTheory.Majorana
