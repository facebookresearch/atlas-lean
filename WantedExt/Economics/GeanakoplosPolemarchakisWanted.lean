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

/-- The state-separable polynomial
`∑ s, (c s + ∑ l, b s l * (x s l : ℝ)) +
  ∑ s, ∑ l, ∑ k, Q s l k * (x s l : ℝ) * (x s k : ℝ)`.
It includes constant, linear and quadratic terms, with no factor of one-half. Every
quadratic term uses goods in the same state, and no symmetry condition is imposed on `Q`. -/
def stateQuadratic (S L : ℕ) (c : Fin (S + 1) → ℝ)
    (b : Fin (S + 1) → Fin (L + 1) → ℝ)
    (Q : Fin (S + 1) → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (x : Consumption S L) : ℝ :=
  (∑ s, (c s + ∑ l, b s l * (x s l : ℝ))) +
    ∑ s, ∑ l, ∑ k, Q s l k * (x s l : ℝ) * (x s k : ℝ)

abbrev Coordinates (S L H d : ℕ) :=
  ((Fin (H + 1) × Fin (S + 1) × Fin (L + 1)) ⊕ (Fin (H + 1) × Fin d)) → ℝ

/-- Real product coordinates for `z : I × (Fin (H + 1) → U)`. The endowment block,
indexed by `.inl (h, s, l)`, is `z.1.val h s l`. The utility block, indexed by
`.inr (h, j)`, is the `j`th coordinate of `z.2 h` in the chart selected at `w h`,
namely `chartAt (EuclideanSpace ℝ (Fin d)) (w h) (z.2 h) j`. -/
def economyCoordinates (S L H d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] (I : Set (EndowmentVector S L H))
    (w : Fin (H + 1) → U) (z : I × (Fin (H + 1) → U)) : Coordinates S L H d :=
  fun i => match i with
    | .inl (h, s, l) => z.1.val h s l
    | .inr (h, j) => chartAt (EuclideanSpace ℝ (Fin d)) (w h) (z.2 h) j

/-- The pairs `z : I × (Fin (H + 1) → U)` consisting of an endowment in `I` and
household utility parameters such that, for every `h`, `z.2 h` belongs to
`(chartAt (EuclideanSpace ℝ (Fin d)) (w h)).source`. The first component's membership
in `I` is enforced by its subtype; the displayed chart-source test is the remaining
membership condition. -/
def coordinateDomain (S L H d : ℕ) (U : Type) [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] (I : Set (EndowmentVector S L H))
    (w : Fin (H + 1) → U) : Set (I × (Fin (H + 1) → U)) :=
  {z | ∀ h, z.2 h ∈ (chartAt (EuclideanSpace ℝ (Fin d)) (w h)).source}

/-- Predicates for numeraire-asset economies together with the following defining equivalences.
The state, good, household and asset indices are respectively `Fin (S + 1)`, `Fin (L + 1)`,
`Fin (H + 1)` and `Fin (A + 1)`; good `0` is each state's numeraire. Consumption,
endowments and commodity prices are nonnegative; portfolios and asset prices are real vectors.

An asset-return matrix `R` is complete exactly when `R.rank = S + 1`, and incomplete
exactly when it is not complete. For household `h`, the spot budget at `p` and fixed
portfolio `y` consists of consumption plans `x` satisfying, in every state `s`,
`∑ l, (p s l : ℝ) * ((x s l : ℝ) - (E.endowment h s l : ℝ)) ≤
  (p s 0 : ℝ) * (R s ⬝ᵥ y)`.
The full budget at asset prices `q` consists of pairs `(y, x)` satisfying this condition
and `q ⬝ᵥ y = 0`.

Commodity feasibility means `∑ h, ((x h s l : ℝ) - (E.endowment h s l : ℝ)) ≤ 0`
for every state and good, allowing free disposal. Portfolio feasibility means
`∑ h, y h a = 0` for every asset, and an allocation satisfies both conditions.
Market clearing requires the commodity excess sum to equal zero whenever `0 < p s l`.
A competitive equilibrium is a feasible allocation with market clearing, each household's
pair in its full budget, and utility at least as high as at every pair in that budget.
A spot equilibrium has the same feasibility and clearing conditions, with each household's
consumption in its spot budget and utility maximal over consumption at its fixed portfolio.
An allocation is constrained suboptimal exactly when it is feasible and some alternative
spot equilibrium, at some prices and portfolio allocation, makes every household weakly
better off and at least one strictly better off.

An admissible economy space is `I × (Fin (H + 1) → U)`, where `I` is open and bounded
and every endowment coordinate in `closure I` is strictly positive. The utility parameter
space `U` has Hausdorff, second-countable topology and is a smooth manifold modelled on
`EuclideanSpace ℝ (Fin d)`; `W : U → Utility S L` is injective. For every parameter
`w` there is a radius `ε > 0` such that `‖c‖ < ε`, `‖b‖ < ε` and
`‖fun s l k => Q s l k‖ < ε` imply the existence of `w'` with
`W w' x = W w x + (stateQuadratic S L c b Q x : WithBot ℝ)` for every `x`.
Thus the permitted perturbations include constant, linear and quadratic terms, and the
radius may depend on `w`.

A set `G` of economies is generic exactly when it is open and dense and, for every
choice `w` of household chart centres,
`volume (economyCoordinates S L H d U I w ''
  (coordinateDomain S L H d U I w \ G)) = 0`.
This is Lebesgue nullity of the complement in product endowment and utility-chart
coordinates; no measure on the utility parameter space is supplied. -/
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
