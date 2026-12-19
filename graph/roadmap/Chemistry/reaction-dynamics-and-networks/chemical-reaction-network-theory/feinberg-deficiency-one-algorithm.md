# Feinberg Deficiency One Algorithm for Multiple Positive Steady States

For a regular deficiency-one mass-action network, the existence of rate constants giving two distinct positive steady states in one stoichiometric class is equivalent to the solvability of at least one of finitely many explicitly constructed systems of linear equalities and inequalities.

Fix species $X_1,\dots,X_n$. A reaction network is a finite set $\mathcal{R}$ of reactions $y\to y'$ between complexes $y\neq y'$ in $\mathbb{Z}_{\ge 0}^n$. For rate constants $\kappa\in\mathbb{R}_{>0}^{\mathcal{R}}$ the mass-action system is

$$
\dot x=f_\kappa(x)=\sum_{y\to y'\in\mathcal{R}}\kappa_{y\to y'}\,x^{y}\,(y'-y),\qquad x^{y}=\prod_{i=1}^{n}x_i^{y_i},
$$

with the convention $0^0=1$. The stoichiometric subspace is $S=\mathrm{span}\{y'-y:y\to y'\in\mathcal{R}\}$, and the stoichiometric compatibility class of $x_0\in\mathbb{R}^n_{\ge 0}$ is $P_{x_0}=(x_0+S)\cap\mathbb{R}^n_{\ge 0}$.

Let the network have $m$ complexes, $\ell$ linkage classes (connected components of the reaction graph), $t$ terminal strong linkage classes (strongly connected components with no reaction leaving them), stoichiometric subspace of dimension $s$, and deficiency $\delta=m-\ell-s$. A confluence vector is a vector $g\in\mathbb{R}^{m}$ indexed by complexes with $\sum_y g_y\,y=0$ and $\sum_{y\in L}g_y=0$ for each linkage class $L$; these vectors form a space of dimension $\delta$. Feinberg calls a network regular of deficiency one if $\delta=1$, $t=\ell$, and the further graph-theoretic regularity conditions of the source on the cut links of the reaction graph relative to the confluence vector hold.

For two positive steady states $x^{*}\neq x^{**}$ in a common class put $\mu=\ln x^{**}-\ln x^{*}\in\mathbb{R}^n$, so that $\mu\neq 0$ and $\mathrm{sign}(\mu)$ equals the sign pattern of the nonzero vector $x^{**}-x^{*}\in S$. The algorithm attaches to the network a finite family of systems in the unknown $\mu$, each determined by an admissible partition of the complexes into upper, middle and lower sets compatible with the confluence vector; each system consists of linear equalities $\mu\cdot y=\mu\cdot y'$, strict linear inequalities $\mu\cdot y>\mu\cdot y'$ between the values $\mu\cdot y$ on complexes, and the requirement that the sign pattern of $\mu$ be the sign pattern of some nonzero vector of $S$.

**Theorem.** Let the network be regular of deficiency one. There exist rate constants $\kappa$ for which the mass-action system has two distinct positive steady states in some stoichiometric compatibility class if and only if at least one of the systems of the algorithm has a solution $\mu$. If none of them has a solution, then for every choice of rate constants each set $(x_0+S)\cap\mathbb{R}^n_{>0}$ contains at most one positive steady state. If a system has a solution, the source constructs from it explicit rate constants and two positive steady states $x^{*}$ and $x^{**}=x^{*}\circ e^{\mu}$ in the same class.

## Context

The deficiency-one algorithm turned the question of multiple steady states in isothermal reactors, a nonlinear problem in many rate constants, into a finite linear feasibility test, and it is the basis of widely used software for chemical network analysis.

## Depends on

None.

## Proof depends on

None.

## Expansion

At a positive steady state of a network with $t=\ell$ and $\delta=1$, the vector of complex rates lies in a kernel of the Laplacian-type complex-balance map plus a one-dimensional correction along the confluence vector, so two steady states $x^{*}$ and $x^{**}$ are related through $\mu=\ln(x^{**}/x^{*})$ by sign constraints on the differences $\mu\cdot y-\mu\cdot y'$ across reactions. Regularity orders these differences along the cut links and leads to the upper, middle and lower partition, so the necessary conditions become the finite list of linear systems; conversely, a solution $\mu$ is used to define rate constants for which both $x^{*}$ and $x^{*}\circ e^{\mu}$ are steady states. Needed sub-lemmas: the dimension count for confluence vectors, the structure of the kernel of the kinetic Laplacian when each linkage class has one terminal strong linkage class, the precise regularity conditions and the combinatorics of cut links, and the rate-constant reconstruction from a feasible $\mu$.

## Sources

- M. Feinberg, Chemical reaction network structure and the stability of complex isothermal reactors II. Multiple steady states for networks of deficiency one, Chem. Eng. Sci. 43 (1988) 1–25, [doi:10.1016/0009-2509(88)87122-7](https://doi.org/10.1016/0009-2509%2888%2987122-7)
- M. Feinberg, Multiple steady states for chemical reaction networks of deficiency one, Arch. Rational Mech. Anal. 132 (1995) 371–406, [doi:10.1007/BF00375615](https://doi.org/10.1007/BF00375615)
