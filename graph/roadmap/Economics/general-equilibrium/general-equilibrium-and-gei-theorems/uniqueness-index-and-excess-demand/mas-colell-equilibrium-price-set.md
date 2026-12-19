# Mas-Colell arbitrary equilibrium price sets

General equilibrium theory places no restriction on the set of equilibrium prices beyond compactness: any nonempty compact set of interior relative prices is the equilibrium set of some exchange economy.

**Setting.** Let $\ell\ge 2$ and $\Delta^\circ=\{p\in\mathbb{R}^\ell_{++}:\sum_k p_k=1\}$. For an exchange economy let $E\subseteq\Delta^\circ$ be its set of normalized Walrasian equilibrium prices.

**Theorem (Mas-Colell 1977).** For every nonempty compact set $K\subseteq\Delta^\circ$ there exists a pure exchange economy with $\ell$ consumers, each with continuous, strictly monotone, strictly convex preferences on $\mathbb{R}^\ell_+$ and a strictly positive endowment, such that

$$
E=K .
$$

**Remarks.** Hence uniqueness, finiteness, or connectedness of the equilibrium set cannot follow from the standard assumptions alone; they require restrictions such as gross substitutes or the weak axiom.

## Depends on

- [Walras' law: exhausted budgets give excess demand of value zero](../../dot-product-excess-demand-eq-zero.md)

## Proof depends on

- [Mantel SMD theorem with homothetic preferences](mantel-homothetic-smd.md)

## Expansion

- Construct a continuous field $z$ on $\Delta^\circ$ satisfying Walras' law whose zero set is exactly $K$, for example by scaling a fixed Walras-compatible field by the distance to $K$.
- Choose $\varepsilon$ with $K\subseteq P_\varepsilon$ and arrange that $z$ is the excess demand of a well-behaved economy near the boundary.
- Realize $z$ on $P_\varepsilon$ by $\ell$ consumers via the decomposition theorem and patch the two regions so that no new zeros appear.

## Sources

- [Mas-Colell, A. (1977). On the equilibrium price set of an exchange economy. Journal of Mathematical Economics 4, 117-126.](https://doi.org/10.1016/0304-4068(77)90002-7)
