# Machina local utility analysis

Machina showed that a smooth preference functional over distributions inherits global risk attitudes from its local linear approximations: monotone local utilities give dominance, concave ones give risk aversion.

**Setting.** Let $\mathcal{D}$ be the set of distribution functions on $[0,M]$ with $M > 0$, with the norm $\lVert F - G \rVert = \int_0^M \lvert F(x) - G(x) \rvert\,dx$. A functional $V \colon \mathcal{D} \to \mathbb{R}$ is Fréchet differentiable if for each $F$ there is a continuous *local utility function* $U(\cdot\,;F)$ on $[0,M]$ with

$$
V(G) - V(F) = \int_0^M U(x;F)\,d\bigl(G - F\bigr)(x) + o\bigl(\lVert G - F \rVert\bigr).
$$

**Theorem (Machina 1982).** For Fréchet differentiable $V$: (i) $V(G) \ge V(F)$ whenever $G$ first-order stochastically dominates $F$ if and only if $U(\cdot\,;F)$ is nondecreasing for every $F$; (ii) $V(F) \ge V(G)$ whenever $G$ differs from $F$ by mean-preserving spreads if and only if $U(\cdot\,;F)$ is concave for every $F$.

**Remarks.** For expected utility $U(x;F) = u(x)$ for every $F$. The theorem lets risk attitudes be read off local utilities without the independence axiom.

## Depends on

- [Mean-preserving spread](mean-preserving-spread.md)

## Proof depends on

- [Mean-preserving spread](mean-preserving-spread.md)
- [Rothschild–Stiglitz characterization of increasing risk](rothschild-stiglitz-increasing-risk.md)

## Expansion

- Join $F$ to $G$ by the path $F_s = F + s(G - F)$, $s \in [0,1]$, which stays in $\mathcal{D}$.
- The derivative of $s\mapsto V(F_s)$ on $(0,1)$ is $\int U(x;F_s)\,d(G-F)(x)$. Apply the expected-utility dominance or spread comparison to $F$ and $G$ with utility $U(\cdot\,;F_s)$ to sign this derivative for each $s$. The mean value theorem then signs $V(G)-V(F)$.
- Necessity: apply the property to small perturbations near $F$ and pass to the limit in the derivative.

## Sources

- [Machina, M. J. (1982). Expected utility analysis without the independence axiom. Econometrica 50, 277.](https://doi.org/10.2307/1912631)
