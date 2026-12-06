/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Occupancy and longevity moments from the fundamental matrix

A life cycle with finitely many living stages and an absorbing state, death, is an
absorbing Markov chain. Let `U` be the transient matrix: `U i j` is the probability that a
living individual in stage `j` is alive and in stage `i` one time step later, with spectral
radius below `1`. A path of the chain from a starting stage `j` is the list of living
stages visited before absorption (`pathWeight`); the occupancy count `occCount j l i` is
the number of time steps the path `l` spends in stage `i`, and `longevity l` is the time to
absorption along `l`.

The fundamental matrix `N = (I - U)⁻¹` (`fundamentalMatrix`) exists, and its entries are
the expected occupancy times. The variances of the occupancy times are the entries of
`V = (2 N_dg - I) N - N ⊙ N` (`occVarMatrix`), where `N_dg` is the diagonal matrix with
the diagonal of `N` and `⊙` (`Matrix.hadamard`) is the elementwise product. The longevity
`η` has mean vector `1ᵀ N` (`longMean`) and variance vector `1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ`
(`longVar`). The Neumann series `N = ∑ t, U ^ t` is
`Matrix.hasSum_pow_of_spectralRadius_lt_one`, the invertibility of `1 - U` is
`Matrix.isUnit_one_sub_of_spectralRadius_lt_one`, and that `(1 - U)⁻¹` is entrywise
nonnegative is `Matrix.inv_one_sub_nonneg`.

Sources: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting
effects of unobserved heterogeneity and individual stochasticity in the life history of the southern
fulmar", Journal of Animal Ecology (2018), Section 3.4.1, "Longevity and stage occupancy", Eqs.
(4)-(7), doi:10.1111/1365-2656.12752, which credits the formulas to H. Caswell, Matrix Population
Models, 2nd ed. (2001), H. Caswell, "Applications of Markov chains in demography" (2006), and H.
Caswell, "Stage, age and individual stochasticity in demography", Oikos 118 (2009). -/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Analysis.SpectralRadiusSummable
public import MathlibExt.Analysis.SpectralRadiusSummableReal
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

@[expose] public section

namespace WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

open scoped Topology

/-- **Weight of a chain path.** For the transient matrix `U`, `pathWeight U j l` is the
probability that an individual starting in stage `j` visits the living stages
`l = [x_1, …, x_{k-1}]` and is then absorbed: the product of the one-step probabilities
`U x_{t+1} x_t` along the path times the death probability `1 - ∑ i, U i x_{k-1}` at its
last stage (`1 - ∑ i, U i j` when `l = []`, immediate absorption). -/
def pathWeight {S : Type*} [Fintype S] [DecidableEq S] (U : Matrix S S ℝ) (j : S) :
    List S → ℝ
  | [] => 1 - ∑ i, U i j
  | x :: l => U x j * pathWeight U x l

/-- **Occupancy count along a path.** `occCount j l i` is the number of time steps the path
`l` from the starting stage `j` spends in stage `i`: the count of `i` in `j :: l` (the
states at times `0, …, k - 1` for a path of length `k - 1`, absorbed at time `k`). -/
def occCount {S : Type*} [Fintype S] [DecidableEq S] (j : S) (l : List S) (i : S) : ℕ :=
  (j :: l).count i

/-- **Longevity along a path.** `longevity l = l.length + 1` is the time to absorption
along the path `l`: an individual following `l` is alive at times `0, …, l.length` and
dead from time `l.length + 1` on. -/
def longevity {S : Type*} [Fintype S] [DecidableEq S] (l : List S) : ℕ :=
  l.length + 1

/-- **Fundamental matrix** `N = (I - U)⁻¹` of the transient matrix `U` (Jenouvrier et al.
2018, Eq. (4)), with Lean's matrix inverse, which is `0` when `1 - U` is not invertible. -/
noncomputable def fundamentalMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - U)⁻¹

/-- **Occupancy variance matrix** `V = (2 N_dg - I) N - N ⊙ N` (Jenouvrier et al. 2018,
Eq. (5)): `N_dg` is the diagonal matrix with the diagonal of the fundamental matrix `N`, and
`⊙` (`Matrix.hadamard`) is the elementwise product. -/
noncomputable def occVarMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : Matrix S S ℝ :=
  let N := fundamentalMatrix U
  (((2 : ℝ) • Matrix.diagonal (Matrix.diag N) - 1) * N) - Matrix.hadamard N N

/-- **Mean longevity vector** `η̄ᵀ = 1ᵀ N` (Jenouvrier et al. 2018, Eq. (6)): the row vector
of ones times the fundamental matrix `N`. -/
noncomputable def longMean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : S → ℝ :=
  Matrix.vecMul (fun _ => 1) (fundamentalMatrix U)

/-- **Longevity variance vector** `V(ηᵀ) = 1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ` (Jenouvrier et al.
2018, Eq. (7)): the row vector `1ᵀ N (2N - I)` minus the pointwise square of the mean
longevity vector. -/
noncomputable def longVar {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : S → ℝ :=
  let N := fundamentalMatrix U
  fun j => Matrix.vecMul (fun _ => 1) (N * (((2 : ℝ) • N) - 1)) j -
    longMean U j * longMean U j

/-- **Occupancy times from the fundamental matrix.** Let `U` be the transient matrix of a life
cycle with finitely many living stages `S`: entries nonnegative with column sums at most `1` (the
death probabilities `1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each
path `l` from stage `j` by `pathWeight U j l`. Then the fundamental matrix `N = (1 - U)⁻¹` has as
its entry `N i j` the expected number of time steps that an individual starting in stage `j` spends
in stage `i`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (4), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001,
2006, 2009). -/
public theorem_wanted fundamentalMatrix_occupancy_mean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ i j, (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)) = fundamentalMatrix U i j

/-- **Variances of the occupancy times.** Let `U` be the transient matrix of a life cycle with
finitely many living stages `S`: entries nonnegative with column sums at most `1` (the death
probabilities `1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path
`l` from stage `j` by `pathWeight U j l`. Then the variance of the number of time steps that an
individual starting in stage `j` spends in stage `i` is the entry `V i j` of
`V = (2 N_dg - I) N - N ⊙ N`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (5), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001,
2006, 2009). -/
public theorem_wanted occVarMatrix_occupancy_variance {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ i j, (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ) ^ 2) -
        (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)) ^ 2 = occVarMatrix U i j

/-- **Mean longevity.** Let `U` be the transient matrix of a life cycle with finitely many living
stages `S`: entries nonnegative with column sums at most `1` (the death probabilities
`1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path `l` from stage
`j` by `pathWeight U j l`. Then the mean longevity (time to absorption) of an individual starting in
stage `j` is the entry `j` of `η̄ᵀ = 1ᵀ N`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (6), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001,
2006, 2009). -/
public theorem_wanted longMean_longevity_mean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, (∑' l : List S, pathWeight U j l * (longevity l : ℝ)) = longMean U j

/-- **Variance of longevity.** Let `U` be the transient matrix of a life cycle with finitely many
living stages `S`: entries nonnegative with column sums at most `1` (the death probabilities
`1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path `l` from stage
`j` by `pathWeight U j l`. Then the variance of the longevity of an individual starting in stage `j`
is the entry `j` of `V(ηᵀ) = 1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (7), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001,
2006, 2009). -/
public theorem_wanted longVar_longevity_variance {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, (∑' l : List S, pathWeight U j l * (longevity l : ℝ) ^ 2) -
        (∑' l : List S, pathWeight U j l * (longevity l : ℝ)) ^ 2 = longVar U j

end WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
