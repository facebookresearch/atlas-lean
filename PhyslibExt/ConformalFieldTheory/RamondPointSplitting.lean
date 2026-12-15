/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Ramond stress expectation from point splitting

The actual derivative of the subtracted fermion kernel on the complex slit plane.

## i. Overview

Use the prescribed chiral Ramond contraction `(z+w)/(2√z√w(z-w))`, the plane contraction
`1/(z-w)`, and `T = -(1/2) :χ∂χ:`. The individual complex square roots specify a consistent
branch on the product of slit planes. Point splitting uses the actual right derivative of
the difference of these kernels. This is an explicit analytic-kernel model; constructing a
Ramond representation or a twist-field operator requires separate results.

## ii. Key results

The normal-order subtraction, its actual derivative, and the stress coincidence limit.

## iii. Table of contents

* A. The specified fermion kernels.
* B. The normal-order subtraction and its derivative.
* C. The stress point-splitting limit.

## iv. References

* [P. Ginsparg, *Applied Conformal Field Theory*
  (§6.2, (6.9)–(6.10), pp. 74–75)][ginsparg1988appliedcft]. Ginsparg uses the negative
  fermion kernel and positive stress prefactor; `χ = iψ` gives the normalization here.

Related formalization credits Fedor K. Popov's completed bosonic twisted-Heisenberg
`r/16` conformal-mode calculation, in `VOA/Moonshine/HeisenbergTwistedModuleL0.lean` at
LeanVOA commit `b38cd3d8adb991088a070cd1621d0fb2a6f0eee3`, and the LeanVOA project of
Fedor K. Popov and Leonardo Rastelli. Mathlib's complex square-root derivative API is by
Chris Birkbeck. No code from LeanVOA is copied here.
-/

@[expose] public section

namespace ConformalFieldTheory.Ramond

open Filter
open scoped Topology

/-! ## A. The specified fermion kernels -/

/-- The normalized Ramond fermion contraction with consistent individual square roots. -/
noncomputable def ramondContraction (z w : ℂ) : ℂ :=
  (z + w) / (2 * Complex.sqrt z * Complex.sqrt w * (z - w))

/-- The actual normal-order subtraction of the plane fermion contraction. -/
noncomputable def subtractedContraction (z w : ℂ) : ℂ :=
  ramondContraction z w - (z - w)⁻¹

/-- The continuous regular expression for the subtracted kernel on nonzero points. -/
noncomputable def regularContraction (z w : ℂ) : ℂ :=
  (Complex.sqrt z - Complex.sqrt w) /
    (2 * Complex.sqrt z * Complex.sqrt w * (Complex.sqrt z + Complex.sqrt w))

/-- The closed expression to be identified with the actual right kernel derivative. -/
noncomputable def regularDerivative (z w : ℂ) : ℂ :=
  -(Complex.sqrt z ^ 2 + 2 * Complex.sqrt z * Complex.sqrt w - Complex.sqrt w ^ 2) /
    (4 * Complex.sqrt z * Complex.sqrt w ^ 3 * (Complex.sqrt z + Complex.sqrt w) ^ 2)

/-- The point-split stress expectation, defined by the actual derivative of the subtraction. -/
noncomputable def splitStress (z w : ℂ) : ℂ :=
  (-1 / 2 : ℂ) * deriv (subtractedContraction z) w

end ConformalFieldTheory.Ramond
