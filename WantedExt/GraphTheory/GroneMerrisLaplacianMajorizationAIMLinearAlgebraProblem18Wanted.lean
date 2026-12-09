/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Grone-Merris conjecture (AIM spectra of matrices described by graphs, Question 6)

AIM workshop Spectra of families of matrices described by graphs, digraphs, and sign patterns, open
questions, Question 6 (Grone-Merris conjecture): for a graph `G` with Laplacian eigenvalues `λ =
(λ₁, …, λₙ)` and conjugate degree sequence `d*`, is `λ` majorized by `d*`?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GraphTheory.GroneMerrisLaplacianMajorizationAIMLinearAlgebraProblem18`, along with its
other import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.GroneMerrisLaplacianMajorizationAIMLinearAlgebraProblem18
