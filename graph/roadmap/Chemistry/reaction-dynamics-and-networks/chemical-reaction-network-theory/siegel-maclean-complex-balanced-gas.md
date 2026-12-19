# Siegel–MacLean Global Stability of Complex-Balanced Mechanisms

For a complex-balanced mass-action system, boundary omega-limit points of positive trajectories are confined to faces defined by siphons, and when a stoichiometric compatibility class has no boundary equilibria its complex-balanced equilibrium attracts the whole interior of the class.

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

A nonempty set $Z$ of species is a siphon (semi-locking set) if every reaction whose product complex contains a species of $Z$ also has a species of $Z$ in its reactant complex. For $x\in\mathbb{R}^n_{\ge 0}$ write $\mathrm{zero}(x)=\{i:x_i=0\}$.

**Theorem.** Let $(\mathcal{R},\kappa)$ be complex balanced, let $x_0\in\mathbb{R}^n_{>0}$, let $c_{x_0}$ be the unique complex-balanced equilibrium in $(x_0+S)\cap\mathbb{R}^n_{>0}$, and let $\omega(x_0)$ be the $\omega$-limit set of the solution with $x(0)=x_0$.

- (a) The solution is bounded, $\omega(x_0)$ is nonempty and compact, and $\omega(x_0)$ is either $\{c_{x_0}\}$ or a subset of the set of equilibria lying on the boundary of $\mathbb{R}^n_{\ge 0}$.
- (b) For every $z\in\omega(x_0)$ with $\mathrm{zero}(z)\neq\emptyset$, the set $\{X_i:i\in\mathrm{zero}(z)\}$ is a siphon.
- (c) If the class $P_{x_0}=(x_0+S)\cap\mathbb{R}^n_{\ge 0}$ contains no equilibria on the boundary of $\mathbb{R}^n_{\ge 0}$, then $x(t)\to c_{x_0}$ for every such $x_0$, and $c_{x_0}$ is globally asymptotically stable relative to $P_{x_0}\cap\mathbb{R}^n_{>0}$.

## Context

This result reduces global stability of complex-balanced kinetics to the study of boundary equilibria and siphons, a central step toward the Global Attractor Conjecture; it shows the conjecture holds in every class free of boundary equilibria, for instance whenever no siphon face meets the class.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Horn–Jackson function $G(x)=\sum_i\bigl(x_i(\ln x_i-\ln c_i-1)+c_i\bigr)$ has bounded sublevel sets and is nonincreasing along solutions, which gives boundedness; it is strictly decreasing at positive non-equilibrium points, and an invariance argument that extends $G$ and its dissipation continuously to the closed orthant shows that $\omega(x_0)$ consists of equilibria, which gives (a) since $c_{x_0}$ is locally asymptotically stable relative to its class. For (b), if species in $\mathrm{zero}(z)$ were produced by a reaction none of whose reactants vanish at $z$, then near $z$ that reaction would push those coordinates away from zero at a rate bounded below, contradicting recurrence near $z$. Part (c) follows from (a), since $\omega(x_0)$ cannot consist of boundary equilibria when the class contains none. Needed sub-lemmas: the Horn–Jackson Lyapunov identity, continuity of $G$ on the closed orthant, a LaSalle invariance principle with boundary points, and the siphon lemma for boundary $\omega$-limit points.

## Sources

- D. Siegel and D. MacLean, Global stability of complex balanced mechanisms, J. Math. Chem. 27 (2000) 89–110, [doi:10.1023/A:1019183206064](https://doi.org/10.1023/A:1019183206064)
