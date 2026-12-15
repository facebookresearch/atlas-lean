/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingChainTransferMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!+# Lee–Yang zeros of the periodic Ising chain

## i. Overview

The complex-field partition function is the finite Gibbs sum of the existing periodic
chain energy. The coupling `K = β J` and field `h = β H` are dimensionless. Indices are
periodic: a one-site chain retains its self-bond, and a two-site chain counts its bond twice.

## ii. Main results

The development connects the actual Gibbs sum with the imaginary-field transfer matrix,
the explicit finite-chain zero angles, and the thermodynamic Lee–Yang edge.

## iii. Table of contents

* A. Complex Gibbs sum and imaginary-field transfer matrix.
* B. Finite-chain zero angles and the Lee–Yang edge.

## iv. References

[A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and large-deviation
statistics of the magnetization in the Ising model* (§II.A, (1)–(5), p. 2; §II.C,
(18)–(25), p. 4)][deger2020isingLeeYang].
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PhyslibExt.CondensedMatter.IsingChainLeeYang

open WantedExt.Analysis.IsingChainTransferMatrixWanted

/-! ## A. Complex Gibbs sum and imaginary-field transfer matrix -/

/-- The actual finite Gibbs sum at dimensionless complex field `h` and real coupling `K`.
The zero-field energy is the existing periodic chain energy, with inverse temperature one. -/
noncomputable def partition (N : ℕ) [NeZero N] (K : ℝ) (h : ℂ) : ℂ :=
  ∑ σ : StatMech.ConfigSpace (ZMod N),
    Complex.exp (-(chainEnergy N K 0 σ : ℂ) +
      h * (∑ i : ZMod N, StatMech.Ising.spin σ i : ℝ))

/-- The full transfer matrix at dimensionless complex field, using the existing spin
convention `true ↦ 1`, `false ↦ -1`. -/
noncomputable def transfer (K : ℝ) (h : ℂ) : Matrix Bool Bool ℂ := fun b b' =>
  Complex.exp ((K : ℂ) * (StatMech.Ising.spin id b : ℝ) *
    (StatMech.Ising.spin id b' : ℝ) +
    h * ((StatMech.Ising.spin id b : ℝ) + (StatMech.Ising.spin id b' : ℝ)) / 2)

/-- The reduced imaginary-field transfer matrix, after extracting the bond factor `exp K`.
Its diagonal entries are `exp (±iθ)` and its off-diagonal entries are `t = exp (-2K)`. -/
noncomputable def reducedTransfer (t θ : ℝ) : Matrix Bool Bool ℂ := fun b b' =>
  if b = b' then Complex.exp ((θ : ℂ) * Complex.I * (StatMech.Ising.spin id b : ℝ))
  else (t : ℂ)

/-! ## B. Finite-chain zero angles and the Lee–Yang edge -/

/-- The radius `sqrt (1 - exp (-4K))` appearing in the exact chain zero formula. -/
noncomputable def radius (K : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-4 * K))

/-- The phase of the `k`-th finite-chain zero for a positive chain length `N`. -/
noncomputable def zeroPhase (N k : ℕ) : ℝ := Real.pi * (2 * (k : ℝ) + 1) / (2 * N)

/-- The imaginary magnetic-field angle of the `k`-th exact finite-chain zero.
For `K = 0`, all these angles coincide at `π / 2`.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (24),
p. 4)][deger2020isingLeeYang]. -/
noncomputable def zeroAngle (K : ℝ) (N k : ℕ) : ℝ :=
  Real.arccos (radius K * Real.cos (zeroPhase N k))

/-- The positive imaginary-field Lee–Yang edge `arcsin (exp (-2K))`.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (25),
p. 4)][deger2020isingLeeYang]. -/
noncomputable def edge (K : ℝ) : ℝ := Real.arcsin (Real.exp (-2 * K))

end PhyslibExt.CondensedMatter.IsingChainLeeYang
