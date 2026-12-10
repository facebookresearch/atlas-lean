# Stable limit cycle in a quadrangle network

This page concerns one irreversible quadrangle network, the cycle through the complexes $(0,1), (1,0), (1,2), (0,3)$. It asks whether some choice of rate constants makes this weakly reversible deficiency-one mass-action system oscillate around its positive equilibrium.

**Setting.** A planar mass-action system has two species $X, Y$ with concentrations $x, y > 0$, complexes $(a_i, b_i) \in \mathbb{R}^2$ (meaning $a_i X + b_i Y$), reactions $(i,j)$ with rate constants $\kappa_{ij} > 0$, and dynamics

$$\dot x = \sum_{(i,j)} (a_j - a_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}, \qquad \dot y = \sum_{(i,j)} (b_j - b_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}$$

on $\mathbb{R}^2_+$, with reaction vectors $(a_j - a_i, b_j - b_i)$ spanning $\mathbb{R}^2$. The **irreversible quadrangle** is the cycle $(a_1,b_1) \to (a_2,b_2) \to (a_3,b_3) \to (a_4,b_4) \to (a_1,b_1)$ through four distinct, non-collinear complexes; it is weakly reversible (every reaction lies on a directed cycle of reactions) with deficiency $\delta = 4 - 1 - 2 = 1$. Write $\kappa = (\kappa_1, \kappa_2, \kappa_3, \kappa_4)$, where $\kappa_i > 0$ is the rate constant of the reaction $(a_i,b_i) \to (a_{i+1},b_{i+1})$ (indices mod 4). Here the complexes are $(a_1,b_1) = (0,1)$, $(a_2,b_2) = (1,0)$, $(a_3,b_3) = (1,2)$, $(a_4,b_4) = (0,3)$, that is, the network $Y \to X \to X + 2Y \to 3Y \to Y$. By [Quadrangle permanence and trace stability test](quadrangle-permanence-and-trace-stability-test.md) the system is permanent and has a unique positive equilibrium; "the equilibrium" means this point.

The equilibrium is **repelling** if every nearby orbit other than the equilibrium itself moves away from it. A **limit cycle** is an isolated periodic orbit in $\mathbb{R}^2_+$; it is **stable** if it attracts all nearby orbits.

**Theorem.** Rate constants can produce oscillations: for complexes $(0,1), (1,0), (1,2), (0,3)$ the equilibrium is repelling and surrounded by a stable limit cycle for suitable $\kappa$.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Quadrangle permanence and trace stability test](quadrangle-permanence-and-trace-stability-test.md)

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- B. Boros, J. Hofbauer, "Oscillations in planar deficiency-one mass-action systems", Journal of Dynamics and Differential Equations (2024), Section 3.1, <https://doi.org/10.1007/s10884-021-10051-z>, PMCID PMC10901957.
