# Quadrangle permanence and trace stability test

This page concerns the irreversible quadrangle, a planar mass-action network made of one cycle of four reactions. It asks what holds for every choice of rate constants about the long-term behaviour of the system and its positive equilibrium, and which quantity decides the local stability of that equilibrium.

**Setting.** A planar mass-action system has two species $X, Y$ with concentrations $x, y > 0$, complexes $(a_i, b_i) \in \mathbb{R}^2$ (meaning $a_i X + b_i Y$), reactions $(i,j)$ with rate constants $\kappa_{ij} > 0$, and dynamics

$$\dot x = \sum_{(i,j)} (a_j - a_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}, \qquad \dot y = \sum_{(i,j)} (b_j - b_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}$$

on $\mathbb{R}^2_+$, with reaction vectors $(a_j - a_i, b_j - b_i)$ spanning $\mathbb{R}^2$. The **deficiency** is $\delta = m - \ell - s$, where $m$ is the number of complexes, $\ell$ the number of linkage classes (connected components of the reaction graph) and $s$ the rank of the reaction vectors. A network is **weakly reversible** if every reaction is part of a directed cycle of reactions. The system is **permanent** if there is a compact set $K \subseteq \mathbb{R}^2_+$ such that every solution starting in $\mathbb{R}^2_+$ lies in $K$ from some time $\tau_0 \ge 0$ on.

The **irreversible quadrangle** is the cycle $(a_1,b_1) \to (a_2,b_2) \to (a_3,b_3) \to (a_4,b_4) \to (a_1,b_1)$ through four distinct, non-collinear complexes; it is weakly reversible with $\delta = 4 - 1 - 2 = 1$. The **Jacobian** is the matrix of partial derivatives of the right-hand side of the dynamics with respect to $(x, y)$ at the equilibrium, and its trace and determinant are those of this matrix. A **center-focus** is an equilibrium whose Jacobian has purely imaginary eigenvalues, so that the linear part alone does not decide its stability.

**Theorem.** For all rate constants the quadrangle system is permanent and has a unique positive equilibrium, at which the Jacobian has positive determinant. Hence the equilibrium is asymptotically stable when the trace is negative, repelling when the trace is positive (and then a stable limit cycle exists by permanence and the Poincaré–Bendixson theorem), and a center-focus when the trace vanishes.

## Expansion

The deficiency-one theorem gives uniqueness and nondegeneracy of the equilibrium; permanence of weakly reversible planar systems and the index $+1$ of the equilibrium force the determinant to be positive, so only the trace decides local stability.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- B. Boros, J. Hofbauer, "Oscillations in planar deficiency-one mass-action systems", Journal of Dynamics and Differential Equations (2024), Section 3 (discussion of the quadrangle before Section 3.1), <https://doi.org/10.1007/s10884-021-10051-z>, PMCID PMC10901957.
