# Wald uniqueness under the weak axiom for market demand

When market excess demand satisfies the weak axiom, the equilibrium price set is convex; under the strict weak axiom the equilibrium is unique up to scale.

**Setting.** Let $z:\mathbb{R}^\ell_{++}\to\mathbb{R}^\ell$ be homogeneous of degree zero with Walras' law, and let $E=\{p\in\mathbb{R}^\ell_{++}:z(p)=0\}$.

**Theorem (Wald 1951).** (i) If $z$ satisfies the weak axiom, then $E$ is a convex cone. (ii) If $z$ satisfies the strict weak axiom, then $E$ is empty or a single ray $\{\alpha p^*:\alpha>0\}$.

**Proof sketch.** (i) $E$ is a cone by homogeneity. Let $p,p'\in E$, $\alpha\in(0,1)$ and $p''=\alpha p+(1-\alpha)p'$. If $z(p'')\neq 0$, Walras' law gives

$$
\alpha\,p\cdot z(p'')+(1-\alpha)\,p'\cdot z(p'')=0,
$$

so say $p\cdot z(p'')\le 0$. Since $z(p'')\neq z(p)=0$, the weak axiom gives $p''\cdot z(p)>0$, contradicting $z(p)=0$. (ii) If $p,p'\in E$ are not proportional, then $p\cdot z(p')=0\le 0$, so the strict axiom gives $p'\cdot z(p)>0$, again contradicting $z(p)=0$.

## Depends on

- [Weak axiom for market excess demand](weak-axiom-for-market-excess-demand.md)

## Proof depends on

None.

## Sources

- [Wald, A. (1951). On Some Systems of Equations of Mathematical Economics. Econometrica 19, 368-403.](https://doi.org/10.2307/1907464)
