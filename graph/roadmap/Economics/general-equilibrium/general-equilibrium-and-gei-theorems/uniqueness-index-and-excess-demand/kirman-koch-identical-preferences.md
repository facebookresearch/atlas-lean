# Kirman-Koch excess demand with identical preferences

The arbitrariness of market excess demand survives even when all consumers share one preference relation and own collinear endowments, so homogeneity of tastes alone yields no aggregate structure.

**Setting.** Fix $\ell\ge 2$, $\varepsilon\in(0,1/\ell)$ and $P_\varepsilon$ as in the Mantel theorem. Let $z:P_\varepsilon\to\mathbb{R}^\ell$ be continuous with $p\cdot z(p)=0$ on $P_\varepsilon$.

**Theorem (Kirman and Koch 1986).** There exist a single continuous, strictly monotone, strictly convex preference relation on $\mathbb{R}^\ell_+$, a vector $\bar\omega\in\mathbb{R}^\ell_{++}$ and $\ell$ consumers, all with that preference and with collinear endowments

$$
\omega^i=\alpha_i\,\bar\omega,\qquad \alpha_i>0,\quad i=1,\dots,\ell,
$$

whose aggregate excess demand coincides with $z$ on $P_\varepsilon$.

**Remarks.** The shares $\alpha_i$ cannot all be equal and the common preference cannot be homothetic: either restriction makes aggregate excess demand a multiple of an individual one, which satisfies the weak axiom.

## Depends on

- [Mantel SMD theorem with homothetic preferences](mantel-homothetic-smd.md)

## Proof depends on

None.

## Expansion

- Reduce to constructing one preference whose income expansion paths, evaluated at the incomes $\alpha_i\,p\cdot\bar\omega$, produce prescribed individual excess demands.
- Decompose $z$ into $\ell$ income-indexed pieces compatible with a single demand system on $P_\varepsilon$.
- Verify integrability of the resulting demand on the compact domain and sum to recover $z$.

## Sources

- [Kirman, A. P. and Koch, K.-J. (1986). Market Excess Demand in Exchange Economies with Identical Preferences and Collinear Endowments. Review of Economic Studies 53, 457-463.](https://doi.org/10.2307/2297640)
