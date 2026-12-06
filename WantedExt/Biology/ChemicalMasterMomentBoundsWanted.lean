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

/-!
# Semidefinite-programming bounds on stationary moments of the chemical master equation

Outer SDP approximations of the rational moments of stationary CME solutions
with rational propensities, and the resulting monotone moment bounds.
-/

@[expose] public section

namespace WantedExt.Biology.ChemicalMasterMomentBoundsWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped BigOperators

/-- Multi-indices `β : Fin n → ℕ` of total degree at most `d`, as a `Finset`. -/
def multiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    (fun β => (∑ i, β i) ≤ d)

/-- Moment-matrix index set: multi-indices with `2 * |β| ≤ d`, i.e. `|β| ≤ ⌊d/2⌋`. -/
def momentMatrixIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    (fun β => 2 * (∑ i, β i) ≤ d)

/-- Localizing-matrix index set: multi-indices with `2 * |β| + 1 ≤ d`,
i.e. `|β| ≤ ⌊(d-1)/2⌋`, stated so the set is empty when `d = 0`. -/
def localMatrixIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    (fun β => 2 * (∑ i, β i) + 1 ≤ d)

/-- The monomial `x^β = ∏ i, x i ^ β i` at a count vector `x`, as a real number. -/
noncomputable def monomialEval {n : ℕ} (x β : Fin n → ℕ) : ℝ :=
  ∏ i, (x i : ℝ) ^ β i

/-- Evaluation of a real multivariate polynomial at a count vector. -/
noncomputable def polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℕ) : ℝ :=
  MvPolynomial.eval (fun i => (x i : ℝ)) p

/-- The coefficient of `x^β` in a real multivariate polynomial. -/
noncomputable def polyCoeff {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (β : Fin n → ℕ) : ℝ :=
  p.coeff (Finsupp.equivFunOnFinite.symm β)

/-- The net stoichiometric vector `v_j = prod j - src j` of reaction `j`,
the change in molecule numbers when it fires. -/
def stoichVec {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m)) (j : Fin m) :
    Fin n → ℤ :=
  fun i => (N.prod j i : ℤ) - (N.src j i : ℤ)

/-- `π` is a stationary solution of the chemical master equation of the stochastic reaction
network `crn` on the state space `S`: `π ≥ 0`, `π` vanishes off `S`, `∑_x π(x) = 1`, and at every
`x ∈ S` the flux out `π(x) ∑_j a_j(x)` equals the flux in `∑_j π(w_j) a_j(w_j)` over the reactions
`j` with `prod_j ≤ x`, where `w_j = x - prod_j + src_j` is the state from which reaction `j` leads
to `x` and `a_j` is the propensity of `crn`. -/
def IsStationarySolution {n m : ℕ} (crn : StochasticCRN (Fin n) (Fin m))
    (S : Set (Fin n → ℕ)) (π : (Fin n → ℕ) → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧
  (∀ x ∉ S, π x = 0) ∧
  HasSum π 1 ∧
  ∀ x ∈ S, π x * (∑ j, crn.propensity j x) =
    ∑ j ∈ Finset.univ.filter (fun j => crn.network.prod j ≤ x),
      π (crn.network.unfire j x) * crn.propensity j (crn.network.unfire j x)

/-- The polynomial `g_α(x) = s(x) * Qx^α
= ∑ j, b j x * ((x + v_j)^α - x^α)`, where `v_j = prod j - src j` is the net
stoichiometric vector of reaction `j`. The shifted monomial is
`∏ i, (X i + C (prod - src))^α i`. -/
noncomputable def gPoly {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (α : Fin n → ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j, (b j * (((∏ i, (MvPolynomial.X i +
      MvPolynomial.C ((stoichVec N j i : ℝ))) ^ α i)) -
    (∏ i, (MvPolynomial.X i) ^ α i)))

/-- Truncated dot product `∑_{|β| ≤ d'} c β * y β` of a coefficient vector `c`
with a moment vector `y`. -/
noncomputable def dotTrunc {n : ℕ} (c y : (Fin n → ℕ) → ℝ) (d : ℕ) : ℝ :=
  ∑ β ∈ multiIndices n d, c β * y β

/-- The moment matrix `[M^0_d(y)]_{αβ} = y_{α+β}` over `|α|, |β| ≤ ⌊d/2⌋`. -/
noncomputable def momentMatrix {n : ℕ} (y : (Fin n → ℕ) → ℝ) (d : ℕ) :
    Matrix ↥(momentMatrixIndices n d) ↥(momentMatrixIndices n d) ℝ :=
  fun α β => y (α.1 + β.1)

/-- The localizing matrix `[M^i_d(y)]_{αβ} = y_{α+β+e_i}` over
`|α|, |β| ≤ ⌊(d-1)/2⌋`, where `e_i` is the `i`-th unit multi-index. -/
noncomputable def localMatrix {n : ℕ} (y : (Fin n → ℕ) → ℝ) (d : ℕ)
    (i : Fin n) :
    Matrix ↥(localMatrixIndices n d) ↥(localMatrixIndices n d) ℝ :=
  fun α β => y (α.1 + β.1 + Function.update (0 : Fin n → ℕ) i 1)

/-- The spectrahedron `E^d`: moment vectors `y` satisfying the moment equations
`y^T g_α = 0` for `|α| + d_b ≤ d + 1` (i.e. `|α| ≤ d - d_b + 1`), the
normalization `y^T s = 1` summed over `|β| ≤ d`, and the
semidefinite constraints `M^i_d(y) ⪰ 0` for `i = 0, 1, …, n`. -/
def spectrahedron {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b _d_s d : ℕ) : Set ((Fin n → ℕ) → ℝ) :=
  {y | (∀ α : Fin n → ℕ, (∑ i, α i) + d_b ≤ d + 1 →
      dotTrunc (fun β => polyCoeff (gPoly N b α) β) y d = 0) ∧
    dotTrunc (fun β => polyCoeff s β) y d = 1 ∧
    Matrix.PosSemidef (momentMatrix y d) ∧
    ∀ i, Matrix.PosSemidef (localMatrix y d i)}

/-- The SDP lower bound `L^{d'}_f = inf {f^T y : y ∈ E^{d'}}`, in `EReal` since
the feasible values need not be bounded below. -/
noncomputable def lowerBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sInf {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The SDP upper bound `U^{d'}_f = sup {f^T y : y ∈ E^{d'}}`, in `EReal` since
the feasible values need not be bounded above. -/
noncomputable def upperBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sSup {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The stationary average `⟨f/s⟩_π = ∑ x, π x * (f x / s x)`. -/
noncomputable def stationaryAvg {n : ℕ} (π : (Fin n → ℕ) → ℝ)
    (f s : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑' x, π x * (polyEval f x / polyEval s x)

/-- The rational-moment vector `z_β = ⟨x^β/s⟩_π
= ∑' x, π x * (x^β / s x)` of a stationary solution `π`. -/
noncomputable def rationalMomentVec {n : ℕ} (π : (Fin n → ℕ) → ℝ)
    (s : MvPolynomial (Fin n) ℝ) : (Fin n → ℕ) → ℝ :=
  fun β => ∑' x, π x * (monomialEval x β / polyEval s x)

/-- **Moment equations and outer SDP approximation for stationary solutions of the chemical
master equation.** Consider a stochastic reaction network `crn` with `n` species and `m` reactions,
whose propensities `a_j` are nonnegative and vanish unless the reactants of reaction `j` are present
(the fields of `StochasticCRN`), on a state space `S ⊆ ℕ^n` closed under firing a reaction with
nonzero propensity, the operative content of the source's conservative rate matrix. On `S` the
propensities are rational, `a_j = b_j / s`, with polynomials `b_j` of degree at most `d_b` and a
common denominator `s`, positive on `S`, of degree at most `d_s ≤ d`. Let `π` be a stationary
solution (`πQ = 0`, `IsStationarySolution`) with finite rational moments `z_β = ⟨x^β/s⟩` for
`|β| ≤ d + 1` (Assumption 1), and assume the source's degree claim `deg g_α = |α| + d_b - 1`,
in the form that `g_α` has no coefficient beyond degree `d` when `|α| + d_b ≤ d + 1`.
Then the rational-moment vector `z` satisfies the moment equations
`z^T g_α = 0` for `|α| ≤ d - d_b + 1` (Lemma 3) and lies in the spectrahedron `E^d` (Lemma 5).

Source: Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5. -/
theorem_wanted rationalMomentVec_mem_spectrahedron {n m : ℕ}
    (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d : ℕ) (π : (Fin n → ℕ) → ℝ)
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
      ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff (gPoly crn.network b α) β = 0) :
    rationalMomentVec π s ∈ spectrahedron crn.network b s d_b d_s d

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
