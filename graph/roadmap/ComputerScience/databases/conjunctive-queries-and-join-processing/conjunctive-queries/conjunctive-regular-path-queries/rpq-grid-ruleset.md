# The fixed grid ruleset for the regular path query reduction

Let $a$ and $b$ be distinct constant symbols, and put $D_{\mathrm{grid}}=\{\mathrm{Succ}(a,b),\mathrm{Zero}(a)\}$. Use a unary predicate $\mathrm{Zero}$, a ternary predicate $\mathrm{GridPoint}$, and binary predicates for all other relation symbols below. The names $H$ and $V$ abbreviate rule bodies, not additional predicates:

$$
\begin{aligned}
H(x,x',y,z,z')={}&\mathrm{XCoord}(z,x)\land\mathrm{YCoord}(z,y)\land\mathrm{XCoord}(z',x')\land\mathrm{YCoord}(z',y)\land\mathrm{Succ}(x,x'),\\
V(x,y,y',z,z')={}&\mathrm{XCoord}(z,x)\land\mathrm{YCoord}(z,y)\land\mathrm{XCoord}(z',x)\land\mathrm{YCoord}(z',y')\land\mathrm{Succ}(y,y').
\end{aligned}
$$

The ruleset $\mathcal R_{\mathrm{grid}}$ consists of the following ten rules. Variables not explicitly existentially quantified are universally quantified within their rule.

$$
\begin{aligned}
\mathrm{Succ}(x,x')&\to\exists x''\,\mathrm{Succ}(x',x''),\\
\mathrm{Succ}(x,x')\land\mathrm{Succ}(y,y')&\to\exists z\,\mathrm{GridPoint}(x,y,z),\\
\mathrm{GridPoint}(x,y,z)&\to\mathrm{XCoord}(z,x),\\
\mathrm{GridPoint}(x,y,z)&\to\mathrm{YCoord}(z,y),\\
H(x,x',y,z,z')&\to\mathrm{IncX}(z,z'),\\
V(x,y,y',z,z')&\to\mathrm{IncY}(z,z'),\\
\mathrm{IncX}(z,z')&\to\mathrm{DecX}(z',z),\\
\mathrm{IncY}(z,z')&\to\mathrm{DecY}(z',z),\\
\mathrm{XCoord}(z,x)\land\mathrm{Zero}(x)&\to\mathrm{XZero}(z,z),\\
\mathrm{YCoord}(z,y)\land\mathrm{Zero}(y)&\to\mathrm{YZero}(z,z).
\end{aligned}
$$

Write $\operatorname{Ch}(D,\mathcal R)$ for the Skolem chase of a database $D$ under a ruleset $\mathcal R$. In $\operatorname{Ch}(D_{\mathrm{grid}},\mathcal R_{\mathrm{grid}})$, number the successor chain starting at $a$ from zero. The point $(i,j)$, for $i,j\in\{0,1,2,\ldots\}$, names the grid witness at the $i$th and $j$th terms of that chain. The six path predicates give the directed unit increments in the two coordinates, their reverses, and a loop for each coordinate that equals zero, respectively.

## Depends on

- [Regular path query entailment under existential rules](regular-path-queries-under-existential-rules.md)

## Proof depends on

None.

## Sources

- Piotr Ostropolski-Nalewaja and Sebastian Rudolph, "The Sticky Path to Expressive Querying: Decidability of Navigational Queries under Existential Rules", KR 2024, doi:10.24963/kr.2024/54; arXiv:2407.14384v1, Section 2.1 for the Skolem chase, and Sections 3.1–3.2, Definition 8 and Figure 1, pp. 7–10.
