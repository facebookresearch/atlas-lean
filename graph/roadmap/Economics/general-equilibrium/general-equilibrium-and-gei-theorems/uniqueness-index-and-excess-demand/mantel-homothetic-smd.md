# Mantel SMD theorem with homothetic preferences

Walras' law and continuity are essentially the only restrictions on market excess demand away from the boundary, even when every consumer has homothetic preferences.

**Setting.** Fix $\ell\ge 2$ and $\varepsilon\in(0,1/\ell)$. Let

$$
P_\varepsilon=\Big\{p\in\mathbb{R}^\ell:\ \sum_{k=1}^{\ell}p_k=1,\ p_k\ge\varepsilon\ \text{for all}\ k\Big\}.
$$

Let $z:P_\varepsilon\to\mathbb{R}^\ell$ be continuous with $p\cdot z(p)=0$ for all $p\in P_\varepsilon$; extend it to the cone over $P_\varepsilon$ by homogeneity of degree zero.

**Theorem (Mantel 1976).** There exist $\ell$ consumers, each with a continuous, strictly monotone, strictly convex and homothetic preference relation on $\mathbb{R}^\ell_+$ and an endowment in $\mathbb{R}^\ell_{+}\setminus\{0\}$, whose aggregate excess demand coincides with $z$ on $P_\varepsilon$.

**Remarks.** The restriction to $P_\varepsilon$ is essential: near the boundary market excess demand must blow up. Without homotheticity the result is the Sonnenschein-Mantel-Debreu theorem.

## Depends on

- [Walras' law: exhausted budgets give excess demand of value zero](../../dot-product-excess-demand-eq-zero.md)

## Proof depends on

None.

## Expansion

- Decompose $z$ on $P_\varepsilon$ into a sum of $\ell$ continuous fields, each of the form of an individual excess demand with endowment on a coordinate axis and satisfying the strong axiom of revealed preference.
- Rationalize each field by a homothetic, strictly monotone, strictly convex preference, constructing indifference surfaces from the field on the compact domain and extending outside it.
- Sum the individual excess demands to recover $z$ on $P_\varepsilon$.

## Sources

- [Mantel, R. R. (1976). Homothetic preferences and community excess demand functions. Journal of Economic Theory 12, 197-201.](https://doi.org/10.1016/0022-0531(76)90073-9)
