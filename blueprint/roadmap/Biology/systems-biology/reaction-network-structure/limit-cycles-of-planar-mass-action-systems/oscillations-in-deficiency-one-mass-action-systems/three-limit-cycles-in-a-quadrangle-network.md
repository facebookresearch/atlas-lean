# Three limit cycles in a quadrangle network

This page concerns the irreversible quadrangle network through the complexes $(0,1), (0,0), (1,2), (1,5)$. It asks how many limit cycles this weakly reversible deficiency-one mass-action system can have when its rate constants vary.

**Setting.** A planar mass-action system has two species $X, Y$ with concentrations $x, y > 0$, complexes $(a_i, b_i) \in \mathbb{R}^2$ (meaning $a_i X + b_i Y$), reactions $(i,j)$ with rate constants $\kappa_{ij} > 0$, and dynamics

$$\dot x = \sum_{(i,j)} (a_j - a_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}, \qquad \dot y = \sum_{(i,j)} (b_j - b_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}$$

on $\mathbb{R}^2_+$, with reaction vectors $(a_j - a_i, b_j - b_i)$ spanning $\mathbb{R}^2$. The **irreversible quadrangle** is the cycle $(a_1,b_1) \to (a_2,b_2) \to (a_3,b_3) \to (a_4,b_4) \to (a_1,b_1)$ through four distinct, non-collinear complexes; it is weakly reversible (every reaction lies on a directed cycle of reactions) with deficiency $\delta = 4 - 1 - 2 = 1$. Here the complexes are $(a_1,b_1) = (0,1)$, $(a_2,b_2) = (0,0)$, $(a_3,b_3) = (1,2)$, $(a_4,b_4) = (1,5)$, that is, the network $Y \to 0 \to X + 2Y \to X + 5Y \to Y$, and the rate constants are $\kappa_1, \dots, \kappa_4 > 0$, one for each reaction. By [Quadrangle permanence and trace stability test](quadrangle-permanence-and-trace-stability-test.md) the system is permanent and has a unique positive equilibrium. A **limit cycle** is an isolated periodic orbit in $\mathbb{R}^2_+$.

**Theorem.** In the irreversible quadrangle, for $(0,1), (0,0), (1,2), (1,5)$ there are rate constants with at least three limit cycles.

## Expansion

Three limit cycles arise by rescaling the equilibrium to $(1,1)$, tuning one parameter to make the trace vanish, and computing focal (Lyapunov) values: where the first focal value $L_1$ changes sign with $L_2 > 0$, successive perturbations create two small cycles inside the large stable cycle guaranteed by permanence.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Quadrangle permanence and trace stability test](quadrangle-permanence-and-trace-stability-test.md)

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- B. Boros, J. Hofbauer, "Oscillations in planar deficiency-one mass-action systems", Journal of Dynamics and Differential Equations (2024), Section 3.2, <https://doi.org/10.1007/s10884-021-10051-z>, PMCID PMC10901957.
