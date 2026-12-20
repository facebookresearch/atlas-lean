# Convex and quasi-convex stability exponents

In the [analytic action–angle setting](analytic-action-angle-data.md), let $n\ge3$ and take $h$ strictly quasi-convex with the uniform index-one steepness bounds on $U$. In particular this covers uniformly positive definite Hessians under the same nonvanishing frequency and uniformity conditions. Use $\omega=\nabla h$; the quasi-convexity condition requires a positive lower bound for $v^TD^2h(I)v$ over unit vectors perpendicular to $\omega(I)$.

For $H=h+\varepsilon f$ one can take **both** the time exponent and the action exponent to be $1/(2n)$. Explicitly, there exist $R_0,T,c,\varepsilon_0>0$ such that whenever $0<\varepsilon<\varepsilon_0$ and the ball $B(I(0),2R_0\varepsilon^{1/(2n)})$ lies in $U$, every initial angle gives

$$
\|I(t)-I(0)\|\le R_0\varepsilon^{1/(2n)}
\quad\text{for}\quad
|t|\le T\varepsilon^{-1/2}\exp(c\varepsilon^{-1/(2n)}).
$$

## Depends on

- [Analytic action–angle data](analytic-action-angle-data.md)
- [Strict quasi-convexity and steepness](strict-quasi-convexity-and-steepness.md)

## Proof depends on

- [Exponential stability with explicit steepness exponents](steep-exponential-stability.md), with $\alpha_j=1$ for every $1\le j<n$.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=3), §1.A, pp. 2–3, the unit-index specialization, and §1.B, Theorem 1, (4)–(5), p. 4. [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x).
- A. Bounemoura and J.-P. Marco, [*Improved exponential stability for near-integrable quasi-convex Hamiltonians*](https://arxiv.org/pdf/1004.1014v2#page=2), §1, pp. 1–2, for the equal exponents, and §2, p. 4, QC$(m)$, for the curvature condition. [Nonlinearity 24 (2011)](https://doi.org/10.1088/0951-7715/24/1/005).
