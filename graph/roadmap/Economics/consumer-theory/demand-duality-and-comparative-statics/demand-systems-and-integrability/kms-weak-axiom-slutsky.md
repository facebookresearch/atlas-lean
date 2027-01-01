# Kihlstrom-Mas-Colell-Sonnenschein weak-axiom theorem

For a differentiable demand function obeying Walras law, the weak axiom forces the Slutsky matrix to be negative semidefinite, and negative definiteness off the price ray conversely implies the weak axiom; symmetry plays no role.

**Setting.** Fix $n\ge2$ and a $C^1$ demand $x:\mathbb{R}^n_{++}\times(0,\infty)\to\mathbb{R}^n_+$, homogeneous of degree zero, with $p\cdot x(p,m)=m$. Its Slutsky matrix has entries

$$
s_{ij}(p,m)=\frac{\partial x_i}{\partial p_j}(p,m)+x_j(p,m)\frac{\partial x_i}{\partial m}(p,m),
$$

and satisfies $p^{\top}S=0$ and $Sp=0$. The weak axiom for demand functions: for all $(p,m),(p',m')$ with $x(p,m)\ne x(p',m')$, if $p\cdot x(p',m')\le m$ then $p'\cdot x(p,m)>m'$.

**Theorem (Kihlstrom, Mas-Colell and Sonnenschein 1976).**

1. If $x$ satisfies the weak axiom, then $v^{\top}S(p,m)v\le0$ for all $(p,m)$ and all $v\in\mathbb{R}^n$.
2. If $v^{\top}S(p,m)v<0$ for all $(p,m)$ and all $v$ not proportional to $p$, then $x$ satisfies the weak axiom.

For $n\ge3$, $S$ need not be symmetric, and the weak axiom alone does not imply symmetry; for $n=2$ the identities $p^{\top}S=0$ and $Sp=0$ already force it.

## Depends on

- [Revealed preference relations and GARP](revealed-preference-relations.md)
- [Demand under locally nonsatiated utility exhausts the budget](../../local-nonsatiation-and-budget-exhaustion/dot-product-eq-of-is-marshallian-demand.md)
- [Marshallian demand is homogeneous of degree zero](../../marshallian-demand/is-marshallian-demand-smul-iff.md)

## Proof depends on

- [Revealed preference relations and GARP](revealed-preference-relations.md)

## Expansion

- For part 1 fix $(p,m)$ and $v$, set $p'=p+\varepsilon v$ and compensate income $m'=p'\cdot x(p,m)$; the weak axiom and Walras law give $(p'-p)\cdot(x(p',m')-x(p,m))\le0$.
- Divide by $\varepsilon^2$ and let $\varepsilon\to0$ to obtain $v^{\top}Sv\le0$.
- For part 2 suppose the weak axiom fails for a pair: $x(p,m)\ne x(p',m')$, $p\cdot x(p',m')\le m$ and $p'\cdot x(p,m)\le m'$. Put $\Delta p=p'-p$ and $\Delta m=m'-m$, and along the straight segment from $(p,m)$ to $(p',m')$ let $g=\Delta p\cdot x-\Delta m$. Then $g\le0$ at the start, $g\ge0$ at the end, and $g'+(\Delta p\cdot\partial_mx)\,g=\Delta p^{\top}S\,\Delta p$. If $p$ and $p'$ are not proportional, then $\Delta p$ is not proportional to any price on the segment, so the right-hand side is negative by strict negativity off the price ray, and a positive integrating factor gives a contradiction. For proportional prices use homogeneity and Walras law.

## Sources

- [Kihlstrom, Mas-Colell and Sonnenschein (1976), The demand theory of the weak axiom of revealed preference, Econometrica 44](https://doi.org/10.2307/1911539)
