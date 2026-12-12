/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kelly–Moser lower bound for ordinary lines

The Kelly–Moser theorem: `n` points of `ℝ²` not all on a line determine at least `3n / 7`
ordinary lines (lines through exactly two of the points), the inequality taken in `ℝ`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace MathlibExt.Geometry.OrdinaryLinesKellyMoserWanted

def ordinaryLines (s : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ L = line[ℝ, p, q] ∧ ∀ r ∈ s, r ∈ L → r = p ∨ r = q}

def ordinaryLinesAtLeastThreeSevenths : Prop :=
  ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) →
    3 * (s.card : ℝ) / 7 ≤ ((ordinaryLines s).ncard : ℝ)

/--
Kelly–Moser lower bound for ordinary lines: `n` points of `ℝ²` not all on one affine line
determine at least `3n / 7` ordinary lines (lines through exactly two of the points), with the
inequality taken in the real numbers.

Source: L. M. Kelly and W. O. J. Moser, On the Number of Ordinary Lines Determined by `n` Points,
Canad. J. Math. 10 (1958), 210–219, Theorem 3.6 (p. 213), for the projective statement,
https://doi.org/10.4153/CJM-1958-024-6; B. Green and T. Tao, On Sets Defining Few Ordinary Lines,
Discrete Comput. Geom. 50 (2013), 409–468, §1 (p. 410), the discussion after Theorem 1.1, for the
bound, and §1, "Projective geometry" (pp. 412–413), for the affine–projective passage,
https://doi.org/10.1007/s00454-013-9518-9; E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and
G. Rote, There Are Not Too Many Magic Configurations, Discrete Comput. Geom. 39 (2008), 3–16, §1
(p. 4), the application to the real affine plane, https://doi.org/10.1007/s00454-007-9023-0.
-/
public theorem_wanted ordinaryLinesAtLeastThreeSevenths_holds : ordinaryLinesAtLeastThreeSevenths

end MathlibExt.Geometry.OrdinaryLinesKellyMoserWanted
