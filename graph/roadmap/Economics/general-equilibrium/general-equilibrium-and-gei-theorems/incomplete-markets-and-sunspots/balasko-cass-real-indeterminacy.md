# Balasko-Cass indeterminacy with nominal assets

With exogenous nominal yields and incomplete markets, generic economies have a continuum of equilibrium allocations: the date-one price levels act as free parameters that change real outcomes.

**Setting.** A nominal-asset GEI economy with $S\ge 2$ states, $L$ goods, $H\ge 2$ households with smooth, differentiably strictly increasing, differentiably strictly quasi-concave utilities satisfying a boundary condition, endowments $e\in\mathbb{R}^{HL(S+1)}_{++}$, and a nominal return matrix $R$ with

$$
1\le\operatorname{rank}R=J<S .
$$

**Conditional real-indeterminacy result.** If, on a locally regular equilibrium branch, the allocation map from relative date-one price levels has positive derivative rank at a point, then its image contains a positive-dimensional smooth submanifold near that allocation. Full column rank of $R$ alone does not imply positive rank of the allocation map. For a generic primitive condition ensuring real indeterminacy, use the general-position hypotheses of the Geanakoplos–Mas-Colell theorem.

**Remarks.** With complete markets ($J=S$) the indeterminacy is purely nominal; the sharp dimension count $S-1$ is the Geanakoplos-Mas-Colell theorem.

## Depends on

- [Nominal-asset GEI economy](nominal-asset-gei-economy.md)

## Proof depends on

None.

## Expansion

- Normalize date-zero prices and treat the vector of date-one price levels as an exogenous parameter.
- For each parameter value, show equilibrium exists and is locally unique for generic endowments, via a transversality argument on the equilibrium equations.
- Show the induced map from price levels to allocations has positive rank for generic endowments, so the image contains a manifold of positive dimension.

## Sources

- Balasko, Y. and Cass, D. (1989). The structure of financial equilibrium with exogenous yields: the case of incomplete markets. Econometrica 57, 135-162.
- [Cass, D. (2006). Musings on the Cass trick. Journal of Mathematical Economics 42, 374-383 (related retrospective, not the original paper).](https://doi.org/10.1016/j.jmateco.2006.04.009)
