/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMapExpansion

/-!
# Eigenvalues and the spectral expansion of a regular multigraph

The pending characterization identifies the absolute spectral expansion with the largest
absolute eigenvalue on the mean-zero subspace. The eigenfunction must be nonzero.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*,
Bull. Amer. Math. Soc. 43 (2006), Section 2.
-/

open scoped BigOperators

namespace MathlibExt.Combinatorics.RotationMap

/-- For a regular multigraph on at least two vertices with positive degree, the absolute
spectral expansion is the largest modulus of an eigenvalue of the normalized walk restricted
to the functions of uniform mean zero.

Source: S. Hoory, N. Linial, A. Wigderson, *Expander Graphs and Their Applications*,
Bulletin of the American Mathematical Society 43 (2006), Section 2. -/
public theorem_wanted walkLambda_isGreatest_abs_eigenvalue {V L : Type*} [Fintype V] [Fintype L]
    [Nonempty L] (G : RotationMap V L) (hV : 1 < Fintype.card V) :
    IsGreatest {a : ℝ | ∃ (t : ℝ) (f : V → ℝ), f ≠ 0 ∧ (𝔼 v, f v) = 0 ∧
      G.normalizedWalk f = t • f ∧ a = |t|} G.walkLambda

end MathlibExt.Combinatorics.RotationMap
