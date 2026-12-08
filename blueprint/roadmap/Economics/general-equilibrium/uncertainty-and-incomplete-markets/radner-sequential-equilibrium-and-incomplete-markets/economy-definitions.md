# Economy Definitions

Predicates for numeraire-asset economies together with the following defining equivalences.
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
coordinates; no measure on the utility parameter space is supplied.
