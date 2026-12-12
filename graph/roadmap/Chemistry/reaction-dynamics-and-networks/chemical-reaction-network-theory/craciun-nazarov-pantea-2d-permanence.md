# Craciun–Nazarov–Pantea Permanence of Two-Species Endotactic Networks

Two-species mass-action systems whose network is endotactic, in particular every weakly reversible one, are permanent uniformly for rate constants varying between fixed positive bounds; for complex-balanced two-species systems this yields convergence to the unique positive equilibrium.

Fix species $X_1,\dots,X_n$. A reaction network is a finite set $\mathcal{R}$ of reactions $y\to y'$ between complexes $y\neq y'$ in $\mathbb{Z}_{\ge 0}^n$. For rate constants $\kappa\in\mathbb{R}_{>0}^{\mathcal{R}}$ the mass-action system is

$$
\dot x=f_\kappa(x)=\sum_{y\to y'\in\mathcal{R}}\kappa_{y\to y'}\,x^{y}\,(y'-y),\qquad x^{y}=\prod_{i=1}^{n}x_i^{y_i},
$$

with the convention $0^0=1$. The stoichiometric subspace is $S=\mathrm{span}\{y'-y:y\to y'\in\mathcal{R}\}$, and the stoichiometric compatibility class of $x_0\in\mathbb{R}^n_{\ge 0}$ is $P_{x_0}=(x_0+S)\cap\mathbb{R}^n_{\ge 0}$.

A point $c\in\mathbb{R}^n_{>0}$ is a complex-balanced equilibrium if for every complex $\eta$

$$
\sum_{y\to\eta\in\mathcal{R}}\kappa_{y\to\eta}\,c^{y}=\sum_{\eta\to y'\in\mathcal{R}}\kappa_{\eta\to y'}\,c^{\eta},
$$

and the system is complex balanced if such a $c$ exists. By the Horn–Jackson theorem every positive equilibrium of a complex-balanced system is then complex balanced, and each set $(x_0+S)\cap\mathbb{R}^n_{>0}$ contains exactly one of them.

**Theorem (permanence of two-species endotactic systems).** For $w\in\mathbb{R}^n$ call a reaction $y\to y'$ $w$-essential if $w\cdot(y'-y)\neq 0$. The network is $w$-endotactic if $w\cdot(y'-y)<0$ for every $w$-essential reaction $y\to y'$ whose source $y$ maximizes $w\cdot\tilde y$ over the sources $\tilde y$ of all $w$-essential reactions, and endotactic if it is $w$-endotactic for every $w\in\mathbb{R}^n$; every weakly reversible network is endotactic. Let $n=2$, fix $\varepsilon\in(0,1]$, and let the rate constants be measurable functions of time with $\varepsilon\le\kappa_{y\to y'}(t)\le 1/\varepsilon$ for all reactions and all $t\ge 0$. If the network is endotactic, the non-autonomous mass-action system is permanent: for every stoichiometric compatibility class $P$ with $P\cap\mathbb{R}^2_{>0}\neq\emptyset$ there is a compact set $K\subset P\cap\mathbb{R}^2_{>0}$ such that every solution starting in $P\cap\mathbb{R}^2_{>0}$ enters $K$ after a finite time and remains in $K$ afterwards.

**Corollary (two-species global attractor property).** Let $(\mathcal{R},\kappa)$ be a complex-balanced mass-action system with $n=2$ species. For every $x_0\in\mathbb{R}^2_{>0}$ the solution of $\dot x=f_\kappa(x)$, $x(0)=x_0$, exists for all $t\ge 0$, stays in $\mathbb{R}^2_{>0}$, and satisfies $x(t)\to c_{x_0}$ as $t\to\infty$, where $c_{x_0}$ is the unique complex-balanced equilibrium in $(x_0+S)\cap\mathbb{R}^2_{>0}$.

## Context

The Global Attractor Conjecture asserts that complex-balanced equilibria attract the whole interior of their compatibility class; this paper introduced endotactic networks and polygonal trapping regions, proved permanence of two-species endotactic dynamics and thereby the conjecture for two species, techniques that drove later progress on persistence.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Horn–Jackson function $G(x)=\sum_i\bigl(x_i(\ln x_i-\ln c_i-1)+c_i\bigr)$ is a strict Lyapunov function on each positive class, so trajectories are bounded and, by a LaSalle argument, the global attractor property is equivalent to persistence, the absence of $\omega$-limit points on the boundary of the orthant. Persistence is obtained from permanence: one builds a polygon whose edges have outward normals $w$ for which the endotactic condition forces the vector field to point strictly inward on every edge far from the origin or close to the coordinate axes, uniformly over rate constants in $[\varepsilon,1/\varepsilon]$. The needed sub-lemmas are the Horn–Jackson uniqueness and Lyapunov theorem, a LaSalle invariance principle on compact forward-invariant sets, the polygon construction with dominance estimates between monomials, and the reduction of complex-balanced dynamics on a two-dimensional class to the planar endotactic estimate carried out in the source.

## Sources

- G. Craciun, F. Nazarov and C. Pantea, Persistence and permanence of mass-action and power-law dynamical systems, SIAM J. Appl. Math. 73 (2013) 305–329, [doi:10.1137/100812355](https://doi.org/10.1137/100812355)
