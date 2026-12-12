/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Mul

/-!
# Path weights of an absorbing life-cycle chain

A life cycle with finitely many living stages and an absorbing state, death, is an absorbing
Markov chain with transient matrix `U`. `pathWeight U j l` weighs the path from stage `j` through
the living stages `l`, followed by absorption.

## References

* S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting effects of
  unobserved heterogeneity and individual stochasticity in the life history of the southern
  fulmar", Journal of Animal Ecology (2018), Section 3.4.1, doi:10.1111/1365-2656.12752.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

/-- **Weight of a chain path.** For the transient matrix `U`, `pathWeight U j l` is the weight
of the path from stage `j` through the living stages `l = [x_1, …, x_{k-1}]` followed by
absorption: the product of the entries `U x_{t+1} x_t` along the path times
`1 - ∑ i, U i x_{k-1}` at its last stage (`1 - ∑ i, U i j` when `l = []`). -/
def pathWeight {S : Type*} [Fintype S] [DecidableEq S] (U : Matrix S S ℝ) (j : S) :
    List S → ℝ
  | [] => 1 - ∑ i, U i j
  | x :: l => U x j * pathWeight U x l

end WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
