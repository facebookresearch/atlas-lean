/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Domains.Biology.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron

/-!
# Semidefinite-programming bounds on stationary moments of the chemical master equation

The monotone moment bounds that result from outer SDP approximations of the rational moments of
stationary CME solutions with rational propensities. `spectrahedron`, `rationalMomentVec` and
`rationalMomentVec_mem_spectrahedron` are in
`Domains.Biology.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron`.
-/

@[expose] public section

namespace WantedExt.Biology.ChemicalMasterMomentBoundsWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped BigOperators

/-- The SDP lower bound `L^{d'}_f = inf {f^T y : y ∈ E^{d'}}`, in `EReal`. -/
noncomputable def lowerBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sInf {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The SDP upper bound `U^{d'}_f = sup {f^T y : y ∈ E^{d'}}`, in `EReal`. -/
noncomputable def upperBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sSup {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The stationary average `⟨f/s⟩_π = ∑ x, π x * (f x / s x)`. -/
noncomputable def stationaryAvg {n : ℕ} (π : (Fin n → ℕ) → ℝ)
    (f s : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑' x, π x * (polyEval f x / polyEval s x)

/-- **Monotone moment bounds for stationary solutions of the chemical master equation.**
Consider a stochastic reaction network `crn` with `n` species and `m` reactions,
whose propensities `a_j` are nonnegative and vanish unless the reactants of reaction `j` are present
(the fields of `StochasticCRN`), on a state space `S ⊆ ℕ^n` closed under firing a reaction with
nonzero propensity, the operative content of the source's conservative rate matrix. On `S` the
propensities are rational, `a_j = b_j / s`, with polynomials `b_j` of degree at most `d_b` and a
common denominator `s`, positive on `S`, of degree at most `d_s ≤ d`. Let `π` be a stationary
solution (`πQ = 0`, `IsStationarySolution`) with finite rational moments `z_β = ⟨x^β/s⟩` for
`|β| ≤ d + 1` (Assumption 1), and assume the source's degree claim `deg g_α = |α| + d_b - 1`,
in the form that `g_α` has no coefficient beyond degree `d` when `|α| + d_b ≤ d + 1`.
Let `f` be a polynomial of degree at most `d_f`, with `d_s ≤ d_f ≤ d`. With
`L^{d'}_f = inf {f^T y : y ∈ E^{d'}}` and `U^{d'}_f = sup {f^T y : y ∈ E^{d'}}` the semidefinite
programs over the spectrahedra `E^{d'}`, the bounds tighten monotonically around the true moment:
`L^{d_f}_f ≤ L^{d_f+1}_f ≤ ⋯ ≤ L^d_f ≤ ⟨f/s⟩ ≤ U^d_f ≤ ⋯ ≤ U^{d_f}_f` (Corollary 6). The bounds hold
for every stationary solution with these finite moments. The chain starts at `d_f` with
`d_s ≤ d_f`, the source's order convention.

Source: Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5, Corollary 6. -/
theorem_wanted monotone_moment_bounds {n m : ℕ}
    (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d : ℕ) (π : (Fin n → ℕ) → ℝ)
    (f : MvPolynomial (Fin n) ℝ) (d_f : ℕ)
    (hS : ∀ j x, x ∈ S → crn.propensity j x ≠ 0 → crn.network.fire j x ∈ S)
    (ha_rat : ∀ j x, x ∈ S → crn.propensity j x = polyEval (b j) x / polyEval s x)
    (hs_pos : ∀ x ∈ S, 0 < polyEval s x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hs_deg : s.totalDegree ≤ d_s)
    (hds_d : d_s ≤ d)
    (hstat : IsStationarySolution crn S π)
    (hA1 : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x))
    (hg_supp : ∀ α : Fin n → ℕ, (∑ i, α i) + d_b ≤ d + 1 →
      ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff (gPoly crn.network b α) β = 0)
    (hf_deg : f.totalDegree ≤ d_f)
    (hdf_d : d_f ≤ d)
    (hds_df : d_s ≤ d_f) :
    (∀ d₁ d₂ : ℕ, d_f ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ d →
      lowerBound crn.network b s d_b d_s f d₁ ≤ lowerBound crn.network b s d_b d_s f d₂ ∧
      upperBound crn.network b s d_b d_s f d₂ ≤ upperBound crn.network b s d_b d_s f d₁) ∧
    ∀ d' : ℕ, d_f ≤ d' → d' ≤ d →
      lowerBound crn.network b s d_b d_s f d' ≤ (stationaryAvg π f s : EReal) ∧
      (stationaryAvg π f s : EReal) ≤ upperBound crn.network b s d_b d_s f d'

end WantedExt.Biology.ChemicalMasterMomentBoundsWanted
