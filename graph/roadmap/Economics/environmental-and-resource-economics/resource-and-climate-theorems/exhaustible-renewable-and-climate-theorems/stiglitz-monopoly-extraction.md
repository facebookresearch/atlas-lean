# Stiglitz monopoly extraction equals competitive under isoelastic demand

With zero extraction cost and constant-elasticity demand, a resource monopolist extracts along exactly the competitive path; if the demand elasticity rises over time, the monopolist extracts less early and is more conservationist.

**Setting.** Use the exhaustible resource program with $C\equiv0$, stock $S_0>0$ and discount rate $r>0$. Inverse demand is $p=\varphi(t)q^{-1/\varepsilon(t)}$ with $\varphi>0$ continuous and $\varepsilon(t)>1$ continuously differentiable. Assume both the price path rising at rate $r$ and the path with marginal revenue rising at rate $r$ admit initial levels exhausting $S_0$ exactly.

**Theorem (Stiglitz 1976).** Take the continuous positive versions of the extraction paths. Other measurable versions have the same prices and marginal revenues at almost every $t$, but they need not be differentiable, or even continuous, anywhere; so initial values, comparisons at a single date and derivatives below refer to the continuous versions only. Along a competitive equilibrium $p_t=p_0e^{rt}$, and along the monopoly optimum marginal revenue $(1-1/\varepsilon(t))p_t$ grows at rate $r$, so

$$
\frac{\dot p_t}{p_t}=r-\frac{d}{dt}\log\left(1-\frac{1}{\varepsilon(t)}\right).
$$

If $\varepsilon$ is constant, the monopoly and competitive extraction paths coincide. If $\varepsilon$ is strictly increasing, the discounted monopoly price $e^{-rt}p_t$ is strictly decreasing, and $p_t$ grows more slowly than $r$ wherever $\varepsilon'(t)>0$. The initial price is higher and the initial extraction lower than under competition.

## Depends on

- [Exhaustible resource extraction program](exhaustible-resource-extraction-program.md)

## Proof depends on

None.

## Sources

- Stiglitz (1976), Monopoly and the rate of extraction of exhaustible resources, American Economic Review 66, 655-661.
- [Hotelling (1931), The Economics of Exhaustible Resources, Journal of Political Economy 39, 137-175](https://doi.org/10.1086/254195) (competitive benchmark)
- [Stiglitz (1974), Growth with Exhaustible Natural Resources: The Competitive Economy, Review of Economic Studies 41, 139](https://doi.org/10.2307/2296378) (companion paper on competitive resource paths)
