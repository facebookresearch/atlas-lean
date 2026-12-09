/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Finset Set MeasureTheory
open scoped Matrix NNReal ContDiff

namespace WantedExt.Economics.GeanakoplosPolemarchakisWanted

abbrev Consumption (S L : ℕ) := Fin (S + 1) → Fin (L + 1) → ℝ≥0
abbrev Utility (S L : ℕ) := Consumption S L → WithBot ℝ
abbrev Portfolio (A : ℕ) := Fin (A + 1) → ℝ
abbrev Returns (S A : ℕ) := Matrix (Fin (S + 1)) (Fin (A + 1)) ℝ
abbrev EndowmentVector (S L H : ℕ) := Fin (H + 1) → Fin (S + 1) → Fin (L + 1) → ℝ

/-- Household data for a numeraire-asset economy: each `h : Fin (H + 1)` has a nonnegative
state-contingent endowment `endowment h : Fin (S + 1) → Fin (L + 1) → ℝ≥0` and a utility
function `utility h : Consumption S L → WithBot ℝ`, whose values are real numbers or
negative infinity. The asset-return matrix is supplied separately. -/
structure Economy (S L H : ℕ) where
  endowment : Fin (H + 1) → Consumption S L
  utility : Fin (H + 1) → Utility S L

/-- **State-separable quadratic in a consumption plan.** For a nonnegative consumption plan $x$, let
$c_s$ be a real constant, $b_{s\ell}$ a real linear coefficient, and $Q_{s\ell k}$ a real quadratic
coefficient, with $s$ ranging over states and $\ell,k$ over goods. The value of the polynomial is

$$
\sum_s\left(c_s+\sum_\ell b_{s\ell}x_{s\ell}+\sum_{\ell,k}Q_{s\ell k}x_{s\ell}x_{sk}\right).
$$

Each quadratic term uses two goods in the same state. The sum uses ordered pairs of goods, with no
factor of one-half and no symmetry requirement on the coefficients. -/
def stateQuadratic (S L : ℕ) (c : Fin (S + 1) → ℝ)
    (b : Fin (S + 1) → Fin (L + 1) → ℝ)
    (Q : Fin (S + 1) → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (x : Consumption S L) : ℝ :=
  (∑ s, (c s + ∑ l, b s l * (x s l : ℝ))) +
    ∑ s, ∑ l, ∑ k, Q s l k * (x s l : ℝ) * (x s k : ℝ)

abbrev Coordinates (S L H d : ℕ) :=
  ((Fin (H + 1) × Fin (S + 1) × Fin (L + 1)) ⊕ (Fin (H + 1) × Fin d)) → ℝ

/-- **Endowment and utility-chart coordinates of an economy.** Let $I$ be a set of endowment
vectors. Write a point as $(e,u)$, where $e\in I$ and $u_h$ is the utility parameter of household
$h$. For each household choose a centre $w_h$; write $D_h$ for the source of its chart and $f_h$ for
the chart's underlying total function into $d$-dimensional real Euclidean space. The output is a
real vector with two distinct blocks. Its endowment entry indexed by household $h$, state $s$ and
good $\ell$ is $e_{hs\ell}$. Its utility entry indexed by household $h$ and coordinate $j$ is
$(f_h(u_h))_j$. The latter entries are chart coordinates when $u_h\in D_h$; outside $D_h$ they have
no coordinate interpretation. -/
def economyCoordinates (S L H d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] (I : Set (EndowmentVector S L H))
    (w : Fin (H + 1) → U) (z : I × (Fin (H + 1) → U)) : Coordinates S L H d :=
  fun i => match i with
    | .inl (h, s, l) => z.1.val h s l
    | .inr (h, j) => chartAt (EuclideanSpace ℝ (Fin d)) (w h) (z.2 h) j

/-- **Domain of the endowment and utility-chart coordinates.** Let $I$ be a set of endowment vectors
and $U$ the charted utility parameter space. Choose a chart centre $w_h\in U$ for each household
$h$, and let $D_h$ be the source of its chart. The domain consists of pairs $(e,u)$ with $e\in I$
and one parameter $u_h\in U$ per household such that $u_h\in D_h$ for every $h$. The ambient product
already requires $e\in I$; only the chart-source condition remains to be tested. -/
def coordinateDomain (S L H d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] (I : Set (EndowmentVector S L H))
    (w : Fin (H + 1) → U) : Set (I × (Fin (H + 1) → U)) :=
  {z | ∀ h, z.2 h ∈ (chartAt (EuclideanSpace ℝ (Fin d)) (w h)).source}

/-- **Record of the numeraire-asset economy predicates.** A record of predicates on return
matrices, budgets, allocations, equilibria, constrained suboptimality, admissible economy
spaces and generic sets, each field paired with a field stating its defining equivalence:
`complete` with `complete_iff`, `incomplete` with `incomplete_iff`, `spotBudget` with
`mem_spotBudget`, `budget` with `mem_budget`, `commodityFeasible` with
`commodityFeasible_iff`, `portfolioFeasible` with `portfolioFeasible_iff`, `allocation` with
`allocation_iff`, `clears` with `clears_iff`, `competitiveEquilibrium` with
`competitiveEquilibrium_iff`, `spotEquilibrium` with `spotEquilibrium_iff`,
`constrainedSuboptimal` with `constrainedSuboptimal_iff`, `admissibleSpace` with
`admissibleSpace_iff`, and `generic` with `generic_iff`. The model these fields specify is
stated by `geanakoplosPolemarchakisEconomy`. -/
structure EconomyDefinitions (S L H A : ℕ) where
  complete : Returns S A → Prop
  complete_iff : ∀ R, complete R ↔ R.rank = S + 1
  incomplete : Returns S A → Prop
  incomplete_iff : ∀ R, incomplete R ↔ ¬ complete R
  spotBudget : Economy S L H → Returns S A → Consumption S L → Fin (H + 1) →
    Portfolio A → Set (Consumption S L)
  mem_spotBudget : ∀ E R p h y x, x ∈ spotBudget E R p h y ↔
    ∀ s, (fun l => (p s l : ℝ)) ⬝ᵥ
      (fun l => (x s l : ℝ) - (E.endowment h s l : ℝ)) ≤
        (p s 0 : ℝ) * (R s ⬝ᵥ y)
  budget : Economy S L H → Returns S A → Portfolio A → Consumption S L →
    Fin (H + 1) → Set (Portfolio A × Consumption S L)
  mem_budget : ∀ E R q p h y x, (y, x) ∈ budget E R q p h ↔
    q ⬝ᵥ y = 0 ∧ x ∈ spotBudget E R p h y
  commodityFeasible : Economy S L H → (Fin (H + 1) → Consumption S L) → Prop
  commodityFeasible_iff : ∀ E x, commodityFeasible E x ↔
    ∀ s l, ∑ h, ((x h s l : ℝ) - (E.endowment h s l : ℝ)) ≤ 0
  portfolioFeasible : (Fin (H + 1) → Portfolio A) → Prop
  portfolioFeasible_iff : ∀ y, portfolioFeasible y ↔ ∀ a, ∑ h, y h a = 0
  allocation : Economy S L H → (Fin (H + 1) → Portfolio A) →
    (Fin (H + 1) → Consumption S L) → Prop
  allocation_iff : ∀ E y x, allocation E y x ↔ commodityFeasible E x ∧ portfolioFeasible y
  clears : Economy S L H → Consumption S L → (Fin (H + 1) → Consumption S L) → Prop
  clears_iff : ∀ E p x, clears E p x ↔
    ∀ s l, 0 < p s l → ∑ h, ((x h s l : ℝ) - (E.endowment h s l : ℝ)) = 0
  competitiveEquilibrium : Economy S L H → Returns S A → Portfolio A → Consumption S L →
    (Fin (H + 1) → Portfolio A) → (Fin (H + 1) → Consumption S L) → Prop
  competitiveEquilibrium_iff : ∀ E R q p y x, competitiveEquilibrium E R q p y x ↔
    allocation E y x ∧ clears E p x ∧
      ∀ h, (y h, x h) ∈ budget E R q p h ∧
        ∀ y' x', (y', x') ∈ budget E R q p h → E.utility h x' ≤ E.utility h (x h)
  spotEquilibrium : Economy S L H → Returns S A → (Fin (H + 1) → Portfolio A) →
    Consumption S L → (Fin (H + 1) → Consumption S L) → Prop
  spotEquilibrium_iff : ∀ E R y p x, spotEquilibrium E R y p x ↔
    allocation E y x ∧ clears E p x ∧
      ∀ h, x h ∈ spotBudget E R p h (y h) ∧
        ∀ x', x' ∈ spotBudget E R p h (y h) → E.utility h x' ≤ E.utility h (x h)
  constrainedSuboptimal : Economy S L H → Returns S A → (Fin (H + 1) → Portfolio A) →
    (Fin (H + 1) → Consumption S L) → Prop
  constrainedSuboptimal_iff : ∀ E R y x, constrainedSuboptimal E R y x ↔
    allocation E y x ∧ ∃ p' y' x', spotEquilibrium E R y' p' x' ∧
      (∀ h, E.utility h (x h) ≤ E.utility h (x' h)) ∧
        ∃ h, E.utility h (x h) < E.utility h (x' h)
  admissibleSpace : ∀ (d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U],
    Set (EndowmentVector S L H) → (U → Utility S L) → Prop
  admissibleSpace_iff : ∀ (d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] (I : Set (EndowmentVector S L H))
    (W : U → Utility S L), admissibleSpace d U I W ↔
      IsOpen I ∧ Bornology.IsBounded I ∧
      (∀ e ∈ closure I, ∀ h s l, 0 < e h s l) ∧
      T2Space U ∧ SecondCountableTopology U ∧
      IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) ∞ U ∧
      Function.Injective W ∧
      ∀ w, ∃ ε : ℝ, 0 < ε ∧
        ∀ (c : Fin (S + 1) → ℝ) (b : Fin (S + 1) → Fin (L + 1) → ℝ)
          (Q : Fin (S + 1) → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ),
          ‖c‖ < ε → ‖b‖ < ε → ‖fun s l k => Q s l k‖ < ε →
          ∃ w', ∀ x, W w' x = W w x + (stateQuadratic S L c b Q x : WithBot ℝ)
  generic : ∀ (d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] (I : Set (EndowmentVector S L H)),
    Set (I × (Fin (H + 1) → U)) → Prop
  generic_iff : ∀ (d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] (I : Set (EndowmentVector S L H))
    (G : Set (I × (Fin (H + 1) → U))), generic d U I G ↔
      IsOpen G ∧ Dense G ∧ ∀ w : Fin (H + 1) → U,
        volume (economyCoordinates S L H d U I w ''
          (coordinateDomain S L H d U I w \ G)) = 0

/-- **Geanakoplos–Polemarchakis economy with numeraire assets.** Construct the defining
predicates specified by `EconomyDefinitions`: nonnegative state-contingent consumption and
endowments, utilities in `WithBot ℝ`, unrestricted real portfolios, full-row-rank completeness,
zero-cost asset trades and statewise numeraire budgets, feasible allocations, competitive and
fixed-portfolio spot equilibria, and constrained suboptimality through a Pareto-improving asset
reallocation with spot markets re-clearing. All four index sets are `Fin (n + 1)`; good `0` is
each state's numeraire. The return matrix is fixed when the economy `(e, W)` varies.

The space of economies is `I × (Fin (H + 1) → U)`. Its admissibility specification requires an
open bounded endowment domain with strictly positive closure and a finite-dimensional smooth
utility manifold closed under sufficiently small state-separable quadratic perturbations.
The unspecified manifold details are made explicit using Hausdorff, second-countable smooth
charts and an injective utility parametrization. Quadratics include constant, linear and
quadratic terms, with a positive coefficient-norm radius chosen separately for each utility
parameter. A generic set is open and dense and has a complement of Lebesgue measure zero
in every product endowment and utility chart, using `economyCoordinates` on
`coordinateDomain \ G`; no measure on the utility parameter space is supplied.

Source: J. D. Geanakoplos and H. M. Polemarchakis, "Existence, regularity, and constrained
suboptimality of competitive allocations when the asset market is incomplete", in
*Uncertainty, Information, and Communication*, Cambridge University Press (1986), pp. 65–96,
doi:10.1017/CBO9780511983566.007; Cowles Foundation Discussion Paper 764 (1985), Section 1
(pp. 7–10), Sections 4 and 5. -/
def_wanted geanakoplosPolemarchakisEconomy (S L H A : ℕ) : EconomyDefinitions S L H A

end WantedExt.Economics.GeanakoplosPolemarchakisWanted
