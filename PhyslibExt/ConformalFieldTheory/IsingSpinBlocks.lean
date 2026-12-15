/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reduced four-spin blocks of the Ising model

Explicit real blocks for the spin field of conformal weight `h = 1/16`.

## i. Overview

The reduced chiral four-spin blocks are `H±(x) = sqrt((1 ± sqrt(1-x))/2)`.
Their physical real cross-ratio domain is `0 < x < 1`. The corresponding BPZ equation is
`x(1-x)H'' + (1/2-x)H' + H/16 = 0`. We specify the functions and differential operator
using Mathlib's actual derivatives. This is an explicit block calculation, rather than a
construction of an Ising VOA or a lattice-to-continuum convergence theorem.

## ii. Key results

The draft specifies the two reduced blocks and their BPZ operator. Derivative and crossing
proofs are being completed in this contribution.

## iii. Table of contents

- A. The reduced blocks.

## iv. References

- [E. Ardonne, *CFT-course fall 2008, exercise set 6*, problems 2–3, pp. 1–2]
  [ardonne2008cftset6].
- [P. Di Francesco, P. Mathieu and D. Sénéchal, *Conformal Field Theory*]
  [difrancesco1997cft].

Scope comparison credits Fedor K. Popov and Leonardo Rastelli's LeanVOA project.
Its Lee–Yang inverse-DS BPZ calculation and Moonshine Ising zero-mode results concern
different models or observables. No LeanVOA or TauCeti code is copied here.
-/

@[expose] public section

namespace ConformalFieldTheory.Ising

open Filter
open scoped Topology

/-! ## A. The reduced blocks -/

/-- The reduced spin block with sign `σ`; the physical branches use `σ = ±1`. -/
noncomputable def spinBlock (σ x : ℝ) : ℝ :=
  Real.sqrt ((1 + σ * Real.sqrt (1 - x)) / 2)

/-- The identity-channel reduced four-spin block. -/
noncomputable def blockPlus (x : ℝ) : ℝ := spinBlock 1 x

/-- The energy-channel reduced four-spin block. -/
noncomputable def blockMinus (x : ℝ) : ℝ := spinBlock (-1) x

/-- The reduced Ising BPZ operator at conformal weight `h = 1/16`. -/
noncomputable def bpzOperator (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (1 - x) * deriv (deriv f) x + (1 / 2 - x) * deriv f x + f x / 16

end ConformalFieldTheory.Ising
