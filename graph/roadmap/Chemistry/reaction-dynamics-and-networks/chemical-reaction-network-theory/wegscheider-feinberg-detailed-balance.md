# Feinberg Necessary and Sufficient Conditions for Detailed Balancing

A reversible mass-action network is detailed balanced exactly when two families of rate-constant identities hold: Wegscheider circuit conditions, one per independent cycle of the complex graph, and spanning-forest conditions, one per unit of deficiency. For deficiency zero the circuit conditions alone suffice.

Let $\mathcal{R}$ be a reversible network on $n$ species with $m$ complexes, $\ell$ linkage classes, $p$ reversible reaction pairs, stoichiometric subspace $S$ of dimension $s$, and deficiency $\delta=m-\ell-s$. Orient each pair $e$ as $y_e\rightleftharpoons y'_e$ and set $\nu_e=y'_e-y_e$ and $K_e=\kappa_{y_e\to y'_e}/\kappa_{y'_e\to y_e}>0$. The mass-action system is detailed balanced if there is $c\in\mathbb{R}^n_{>0}$ with $\kappa_{y_e\to y'_e}c^{y_e}=\kappa_{y'_e\to y_e}c^{y'_e}$ for every pair $e$.

Let $\mathcal{G}$ be the undirected graph whose vertices are the complexes and whose edges are the $p$ pairs; it has $\ell$ components, so its cycle space has dimension $p-m+\ell$. Fix a spanning forest $F$ of $\mathcal{G}$, which has $m-\ell$ edges. For each edge $e\notin F$ the fundamental cycle of $e$ with respect to $F$ assigns to each edge $e'$ a coefficient $\epsilon_{e'}\in\{-1,0,1\}$ according to whether $e'$ is traversed along, not at all, or against its orientation.

**Theorem.** The mass-action system is detailed balanced if and only if both of the following hold.

- (Circuit conditions.) For each of the $p-m+\ell$ edges $e\notin F$, the fundamental cycle of $e$ satisfies $\prod_{e'}K_{e'}^{\epsilon_{e'}}=1$.
- (Spanning-forest conditions.) The vectors $\nu_e$, $e\in F$, span $S$, so the relation space $\Lambda=\{\alpha\in\mathbb{R}^{F}:\sum_{e\in F}\alpha_e\nu_e=0\}$ has dimension $\delta$; for a basis $\alpha^{1},\dots,\alpha^{\delta}$ of $\Lambda$,

$$
\prod_{e\in F}K_e^{\alpha^{j}_{e}}=1,\qquad j=1,\dots,\delta .
$$

In particular, if $\delta=0$ the circuit conditions are necessary and sufficient, and if moreover $\mathcal{G}$ is a forest, every choice of rate constants gives a detailed-balanced system. When the conditions hold, the set of detailed-balanced equilibria is $\{c\circ e^{w}:w\in S^{\perp}\}$ for any one of them $c$, with $\circ$ and $e^{w}$ taken coordinatewise.

## Context

Detailed balance is the kinetic expression of microscopic reversibility and thermodynamic consistency; Wegscheider observed the cycle constraints on rate constants in 1901, and Feinberg showed that cycles alone are not enough in general, identifying exactly $\delta$ additional constraints coming from the stoichiometry.

## Depends on

None.

## Proof depends on

None.

## Expansion

Taking logarithms, detailed balance is equivalent to $\ln K_e=\nu_e\cdot\ln c$ for all pairs $e$, so it holds if and only if the vector $(\ln K_e)_e$ lies in the image of the linear map $z\mapsto(\nu_e\cdot z)_e$ from $\mathbb{R}^n$ to $\mathbb{R}^{p}$, that is, if and only if $(\ln K_e)_e$ is orthogonal to the relation space $\{\alpha\in\mathbb{R}^p:\sum_e\alpha_e\nu_e=0\}$. This relation space has dimension $p-s=(p-m+\ell)+\delta$ and is spanned by the fundamental cycle vectors, which are relations because reaction vectors telescope around a cycle, together with the extensions by zero of a basis of $\Lambda$. Sub-lemmas needed: the dimension of the cycle space of a graph with a given number of components, the fact that forest edges span the stoichiometric subspace, the rank count $p-s$, and the exponential and logarithm correspondence between multiplicative and additive conditions.

## Sources

- M. Feinberg, Necessary and sufficient conditions for detailed balancing in mass action systems of arbitrary complexity, Chem. Eng. Sci. 44 (1989) 1819–1827, [doi:10.1016/0009-2509(89)85124-3](https://doi.org/10.1016/0009-2509%2889%2985124-3)
- R. Wegscheider, Über simultane Gleichgewichte und die Beziehungen zwischen Thermodynamik und Reactionskinetik homogener Systeme, Monatsh. Chem. 22 (1901) 849–906, [doi:10.1007/bf01517498](https://doi.org/10.1007/bf01517498)
