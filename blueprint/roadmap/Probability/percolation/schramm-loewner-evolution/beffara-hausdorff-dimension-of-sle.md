# Beffara's theorem on the Hausdorff dimension of $\mathrm{SLE}_\kappa$

For every $\kappa > 0$, the Hausdorff dimension of the chordal $\mathrm{SLE}_\kappa$ trace $\gamma([0, \infty))$ is almost surely equal to $\min(1 + \kappa/8, 2)$.

Let $\kappa > 0$ and let $\gamma : [0, \infty) \to \overline{\mathbb{H}}$ be the chordal $\mathrm{SLE}_\kappa$ trace. Then almost surely,

$$
\dim_{\mathrm{H}}\bigl(\gamma([0, \infty))\bigr) = \min\left(1 + \frac{\kappa}{8},\; 2\right).
$$

Moreover, for $0 < \kappa < 8$, every nontrivial segment $\gamma([a, b])$ ($0 \le a < b$) has almost-sure Hausdorff dimension $d = 1 + \kappa/8$, connecting directly to the positivity of the critical $d$-dimensional Hausdorff gauge measure (and Minkowski content).

## Depends on

- [Positive critical Hausdorff gauge measure of chordal SLE segments](../../stochastic-calculus/sle-gauge-positivity.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](sle-phase-transitions-at-four-and-eight.md)

## Proof depends on

- [Positive critical Hausdorff gauge measure of chordal SLE segments](../../stochastic-calculus/sle-gauge-positivity.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](rohde-schramm-existence-of-sle-trace.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](sle-phase-transitions-at-four-and-eight.md)

## Expansion

Decompose Beffara's dimension proof into three stages:
1. **Upper bound (Rohde–Schramm):** bound the expected number of $\varepsilon$-balls covering $\gamma$ via one-point Green-function / derivative moment estimates to get $\dim_{\mathrm{H}}(\gamma) \le \min(1 + \kappa/8, 2)$.
2. **Two-point Green-function estimate:** for $0 < \kappa < 8$, establish the sharp two-point hitting probability bound of order $\varepsilon^{2(2-d)} |z - w|^{d-2}$ for $\gamma$ passing within $\varepsilon$ of both $z$ and $w$, via local martingales.
3. **Frostman energy method:** apply the second-moment method to construct a Frostman measure of finite $(d - \eta)$-energy supported on $\gamma$ for every $\eta > 0$.

## Sources

- V. Beffara, *The dimension of the SLE curves*, Ann. Probab. 36 (2008), 1421–1452, Theorem 1, [Project Euclid](https://doi.org/10.1214/07-AOP364).
- S. Rohde and O. Schramm, *Basic properties of SLE*, Ann. of Math. (2) 161 (2005), 883–924, [Annals](https://doi.org/10.4007/annals.2005.161.883).
