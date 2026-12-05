/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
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

/-- The predecessor of the state `x` along reaction `j`: `x - prod j + src j`,
computed coordinatewise in `ℕ`. It is the exact difference whenever
`prod j ≤ x`, the only case used below. -/
def predState {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m)) (j : Fin m)
    (x : Fin n → ℕ) : Fin n → ℕ :=
  x - N.prod j + N.src j

/-- `π` is a stationary solution of the chemical master equation: a nonnegative
function supported on `S` with total mass one (`HasSum π 1`) satisfying, at every
state `x ∈ S`, the flux-balance form of `πQ = 0`: the outflow
`π x * ∑ j, a j x` equals the inflow `∑ π(pred) * a(pred)` over the reactions
with `prod j ≤ x`, each with its unique predecessor `predState N j x`.
Given predecessor uniqueness and propensities that vanish without reactants,
this is exactly `πQ(x) = ∑ y, π y * q y x = 0` with the rate matrix
`q(x,y) = ∑ j, a j x * (1_{x+v_j}(y) - 1_x(y))`. -/
def IsStationarySolution {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (S : Set (Fin n → ℕ)) (a : Fin m → (Fin n → ℕ) → ℝ)
    (π : (Fin n → ℕ) → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧
  (∀ x ∉ S, π x = 0) ∧
  HasSum π 1 ∧
  ∀ x ∈ S, π x * (∑ j, a j x) =
    ∑ j ∈ Finset.univ.filter (fun j => N.prod j ≤ x),
      π (predState N j x) * a j (predState N j x)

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
semidefinite constraints `M^i_d(y) ⪰ 0` for `i = 0, 1, …, n`.
For admissible orders `d ≥ d_s ≥ deg s` the order-truncated normalization
covers the full support of `s`, hence agrees with the source; the wanted
statement only instantiates admissible orders. -/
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

/-- **Moment equations, outer SDP approximation, and monotone moment bounds for
stationary solutions of the chemical master equation.** Consider a reaction
network with `n` species and `m` reactions on a state space `S ⊆ ℕ^n`, with
propensities `a_j = b_j / s` sharing a common denominator `s` that is positive
on `S`, of degrees at most `d_b` and `d_s`. Let `π` be a stationary solution
(`πQ = 0`) with finite rational moments `z_β = ⟨x^β/s⟩` for `|β| ≤ d + 1`
(Assumption 1), and let `f` be a polynomial of degree `d_f ≤ d` with
`d_s ≤ d_f`. Then the rational-moment vector `z` satisfies the moment equations
`z^T g_α = 0` for `|α| ≤ d - d_b + 1` (Lemma 3) and lies in the spectrahedron
`E^d` (Lemma 5). With `L^{d'}_f = inf {f^T y : y ∈ E^{d'}}` and
`U^{d'}_f = sup {f^T y : y ∈ E^{d'}}` the semidefinite programs over the
spectrahedra `E^{d'}`, the bounds tighten monotonically around the true moment:
`L^{d_f}_f ≤ L^{d_f+1}_f ≤ ⋯ ≤ L^d_f ≤ ⟨f/s⟩ ≤ U^d_f ≤ ⋯ ≤ U^{d_f}_f`
(Corollary 6). The bounds hold for every stationary solution and need not
converge to the true moment. The state space is closed under firing only at
states where the reaction has nonzero propensity, the operative content of the
source's conservative rate matrix (reactant availability follows from
`ha_vanish`); the support hypothesis on `g_α` is its degree claim
`d_{g_α} = |α| + d_b - 1`. The chain starts at `d_f` with `d_s ≤ d_f`, the
source's order convention.

Source: Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468,
https://arxiv.org/abs/1702.05468: Assumption 1, Lemmas 3 and 5, Corollary 6. -/
theorem_wanted monotone_moment_bounds {n m : ℕ}
    (N : ReactionNetwork (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (a : Fin m → (Fin n → ℕ) → ℝ)
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d : ℕ) (π : (Fin n → ℕ) → ℝ)
    (f : MvPolynomial (Fin n) ℝ) (d_f : ℕ)
    (hS : ∀ j x, x ∈ S → a j x ≠ 0 → x - N.src j + N.prod j ∈ S)
    (ha_nonneg : ∀ j x, 0 ≤ a j x)
    (ha_vanish : ∀ j x, ¬ N.src j ≤ x → a j x = 0)
    (ha_rat : ∀ j x, x ∈ S → a j x = polyEval (b j) x / polyEval s x)
    (hs_pos : ∀ x ∈ S, 0 < polyEval s x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hs_deg : s.totalDegree ≤ d_s)
    (hds_d : d_s ≤ d)
    (hstat : IsStationarySolution N S a π)
    (hA1 : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x))
    (hg_supp : ∀ α : Fin n → ℕ, (∑ i, α i) + d_b ≤ d + 1 →
      ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff (gPoly N b α) β = 0)
    (hf_deg : f.totalDegree ≤ d_f)
    (hdf_d : d_f ≤ d)
    (hds_df : d_s ≤ d_f) :
    rationalMomentVec π s ∈ spectrahedron N b s d_b d_s d ∧
    (∀ d₁ d₂ : ℕ, d_f ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ d →
      lowerBound N b s d_b d_s f d₁ ≤ lowerBound N b s d_b d_s f d₂ ∧
      upperBound N b s d_b d_s f d₂ ≤ upperBound N b s d_b d_s f d₁) ∧
    ∀ d' : ℕ, d_f ≤ d' → d' ≤ d →
      lowerBound N b s d_b d_s f d' ≤ (stationaryAvg π f s : EReal) ∧
      (stationaryAvg π f s : EReal) ≤ upperBound N b s d_b d_s f d'

end WantedExt.Biology.ChemicalMasterMomentBoundsWanted
