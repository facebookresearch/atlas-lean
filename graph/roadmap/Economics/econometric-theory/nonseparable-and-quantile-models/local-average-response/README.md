# Local average response in nonseparable models

If an observed vector $z$ makes the unobservables independent of an endogenous regressor $x$ given $z$ at two regressor values $x'$ and $x''$, every value of $z$ observed at $x'$ is also observed at $x''$, and the outcomes and the effect of the change are integrable, then the average effect on units at $x'$ of moving the regressor from $x'$ to $x''$ equals the difference $E(y \mid x'', z) - E(y \mid x', z)$ averaged over the distribution of $z$ given $x'$; with a scalar monotone index of the unobservables and an exchangeability-type restriction, the whole structural function and the distribution of the index are identified from conditional distribution functions.

## Idea

In panel and group data, the regressors of the other members of a group carry the information that makes the unobservables of one member independent of her own regressor. Conditioning on them turns the problem into one with an exogenous regressor, at the cost of averaging back over the conditioning variables, and works without additivity of the unobservables.

## Statements

- [Identification of the local average response through a conditioning vector](identification-of-the-local-average-response.md)
- [Local average response](local-average-response-at.md): the parameter
- [Finite-change local average response](finite-change-response.md): its finite-change version
- [Conditioning vector](is-conditioning-vector.md): the conditioning restriction
- [Identification of a monotone nonseparable function with an endogenous regressor](identification-of-the-structural-function.md): identification of the full function

## Sources

- J. G. Altonji and R. L. Matzkin, "Cross section and panel data estimators for nonseparable models with endogenous regressors", *Econometrica* 73(4):1053–1102, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00609.x>, Sections 2 and 4.
