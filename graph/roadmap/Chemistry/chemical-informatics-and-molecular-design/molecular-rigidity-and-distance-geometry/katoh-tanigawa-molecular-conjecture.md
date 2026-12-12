# Katoh-Tanigawa Proof of the Molecular Conjecture

A multigraph has an infinitesimally rigid panel-hinge, equivalently molecular, realization in three-space exactly when replacing each edge by five parallel copies yields six edge-disjoint spanning trees, the same count that governs general body-hinge frameworks.

Let $G=(V,E)$ be a finite loopless multigraph. Identify the infinitesimal isometries of $\mathbb{R}^3$ with $\mathfrak{se}(3)\cong\mathbb{R}^6$, a pair $(\omega,t)$ acting by $x\mapsto\omega\times x+t$. A body-hinge realization assigns to each edge $e$ a line $L_e\subset\mathbb{R}^3$, the hinge; write $L_e=\{a_e+\lambda\ell_e:\lambda\in\mathbb{R}\}$ with $\ell_e\neq 0$. An infinitesimal motion is a map $S:V\to\mathfrak{se}(3)$ such that for every edge $e$ with endpoints $u,v$ the relative motion $S(u)-S(v)$ is an infinitesimal rotation about $L_e$, that is, lies in the line $\{\lambda(\ell_e,\,a_e\times\ell_e):\lambda\in\mathbb{R}\}$. The realization is infinitesimally rigid if every infinitesimal motion is constant on $V$.

A panel-hinge realization is a body-hinge realization together with planes $\Pi_v$, $v\in V$, such that $L_e\subset\Pi_u\cap\Pi_v$ for every edge $e$ with endpoints $u,v$; distinct bodies may share a plane. A molecular (hinge-concurrent) realization is a body-hinge realization together with points $c_v$, $v\in V$, such that every hinge incident to $v$ passes through $c_v$; atoms are the bodies and bond lines are the hinges. For an integer $k\ge 1$, $kG$ denotes the multigraph obtained by replacing every edge of $G$ by $k$ parallel copies.

**Theorem.** For a finite loopless multigraph $G$ the following are equivalent:

1. $G$ has an infinitesimally rigid body-hinge realization in $\mathbb{R}^3$;
2. $G$ has an infinitesimally rigid panel-hinge realization in $\mathbb{R}^3$;
3. $G$ has an infinitesimally rigid molecular realization in $\mathbb{R}^3$;
4. $5G$ contains $6$ edge-disjoint spanning trees.

Katoh and Tanigawa prove the equivalence of body-hinge and panel-hinge realizability in every dimension $d\ge 2$, with hinges of dimension $d-2$, panels that are hyperplanes, and the numbers $5$ and $6$ replaced by $D-1$ and $D=\binom{d+1}{2}$. Through the Tay-Whiteley correspondence between molecular frameworks and squares of graphs, the case $d=3$ shows that for a simple graph $H$ of minimum degree at least $2$, the square $H^2$ (vertices joined when at distance at most $2$ in $H$) is generically rigid as a bar-joint framework in $\mathbb{R}^3$ if and only if $5H$ contains $6$ edge-disjoint spanning trees.

## Context

Posed by Tay and Whiteley in 1984, the molecular conjecture justifies modeling a molecule as atoms joined by bond hinges, or as a bar-joint network with bond-stretching and bond-bending bars, and predicting its flexibility by tree-packing counts. Its proof underpins combinatorial rigidity analysis of proteins and other biomolecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

The equivalence of (1) and (4) is the Tay-Whiteley body-hinge theorem, and (2) implies (1) and (3) implies (1) because panel-hinge and molecular realizations are special body-hinge realizations. Items (2) and (3) are exchanged by a polarity of projective three-space, which swaps planes with points and maps lines to lines; infinitesimal rotations correspond to Plücker coordinates of hinge lines in $\Lambda^2\mathbb{R}^4$, on which the polarity acts linearly, so infinitesimal rigidity is preserved after a projective change keeping all points finite. The core implication from (4) to (2) is proved by analysing a minimal counterexample: deficiency forms of the Nash-Williams-Tutte tree-packing theorem, splitting off at degree-two vertices, contraction of proper rigid subgraphs, and explicit panel-hinge realizations in special position whose rank is certified by determinant computations. Needed prerequisites: screw and Plücker coordinates of lines, the Tay-Whiteley body-hinge theorem, Nash-Williams-Tutte tree packing, projective invariance of infinitesimal rigidity, and lower semicontinuity of matrix rank under specialization.

## Sources

- [N. Katoh, S. Tanigawa, A proof of the molecular conjecture, Discrete & Computational Geometry 45 (2011) 647-700](https://doi.org/10.1007/s00454-011-9348-6)
