# Hárs–Tóth Hungarian lemma characterizing mass-action polynomial ODEs

A polynomial vector field on the nonnegative orthant is the mass-action system of some reaction network exactly when every monomial with a negative coefficient in the $i$-th component contains the variable $x_i$.

Let $n\ge1$ and let $P=(P_1,\dots,P_n)$ with $P_i\in\mathbb{R}[x_1,\dots,x_n]$. A *reaction network* on species $X_1,\dots,X_n$ is a finite set of reactions $y\to y'$ with complexes $y\ne y'$ in $\mathbb{Z}^n_{\ge0}$, each with a rate constant $\kappa_{y\to y'}>0$; its *mass-action vector field* is

$$f(x)=\sum_{y\to y'}\kappa_{y\to y'}\,x^{y}\,(y'-y),\qquad x^{y}=\prod_{j=1}^nx_j^{y_j}.$$

$P$ is *mass-action realizable* if $P=f$ for some reaction network.

*Theorem.* $P$ is mass-action realizable iff for every $i$ and every exponent $\alpha\in\mathbb{Z}^n_{\ge0}$ such that the coefficient of $x^\alpha$ in $P_i$ is negative, $\alpha_i\ge1$. Equivalently, for each $i$ the polynomial $P_i(x_1,\dots,x_{i-1},0,x_{i+1},\dots,x_n)$ has only nonnegative coefficients. The zero vector field is realizable by the empty network.

## Context

Undergraduate and graduate reaction kinetics. The lemma (the "Hungarian lemma") separates polynomial models that can arise from chemistry from those that cannot: a species can be consumed only by reactions in which it is a reactant. The realization constructed in the proof is generally not unique, and properties such as weak reversibility or deficiency depend on the chosen realization.

## Depends on

- [Mass Action Field](../../../Biology/systems-biology/reaction-network-structure/disguised-toric-locus/toric-steady-states/mass-action-field.md)

## Proof depends on

- [Mass Action Field](../../../Biology/systems-biology/reaction-network-structure/disguised-toric-locus/toric-steady-states/mass-action-field.md)

## Proof sketch

Necessity: in $f_i$, a monomial $x^y$ with negative coefficient must receive a contribution from at least one reaction $y\to y'$ with $y'_i<y_i$, so $y_i\ge1$. Sufficiency: write $P_i=\sum_\alpha p_{i\alpha}x^\alpha$. For $p_{i\alpha}>0$ add the reaction $\alpha\to\alpha+e_i$ with rate $p_{i\alpha}$; for $p_{i\alpha}<0$ (so $\alpha_i\ge1$) add $\alpha\to\alpha-e_i$ with rate $-p_{i\alpha}$; both complexes lie in $\mathbb{Z}^n_{\ge0}$. Each such reaction contributes exactly $p_{i\alpha}x^\alpha e_i$, so the sum is $P$; merge duplicate reactions by adding rates.

## Sources

- V. Hárs and J. Tóth, *On the inverse problem of reaction kinetics*, in: Qualitative Theory of Differential Equations, Colloq. Math. Soc. János Bolyai 30, North-Holland, 1981, 363–379.
