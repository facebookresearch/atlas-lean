# Dulac global stability of the quadrangle

This page concerns the irreversible quadrangle network, one cycle of four reactions in a planar mass-action system. It asks for which relative positions of its four complexes one can say, for every choice of rate constants, how the solutions behave near and far from the positive equilibrium.

**Setting.** A planar mass-action system has two species $X, Y$ with concentrations $x, y > 0$ and complexes $(a_i, b_i) \in \mathbb{R}^2$ (meaning $a_i X + b_i Y$). The **irreversible quadrangle** is the cycle $(a_1,b_1) \to (a_2,b_2) \to (a_3,b_3) \to (a_4,b_4) \to (a_1,b_1)$ through four distinct, non-collinear complexes; it is weakly reversible (every reaction lies on a directed cycle of reactions) with deficiency $\delta = 4 - 1 - 2 = 1$. Indices are taken mod 4, that is, $a_5 = a_1$, $a_6 = a_2$, $a_7 = a_3$ and $b_5 = b_1$, $b_6 = b_2$, $b_7 = b_3$. With rate constant $\kappa_i > 0$ on the reaction $(a_i,b_i) \to (a_{i+1},b_{i+1})$, the mass-action dynamics on $\mathbb{R}^2_+$ are

$$\dot x = f(x,y) = \sum_{i=1}^4 (a_{i+1} - a_i)\,\kappa_i\,x^{a_i}y^{b_i}, \qquad \dot y = g(x,y) = \sum_{i=1}^4 (b_{i+1} - b_i)\,\kappa_i\,x^{a_i}y^{b_i}.$$

The minima $\min_k a_k$ and $\min_k b_k$ are taken over $k = 1, 2, 3, 4$. By [Quadrangle permanence and trace stability test](quadrangle-permanence-and-trace-stability-test.md) the system has a unique positive equilibrium, that is, a unique equilibrium in $\mathbb{R}^2_+$. A **periodic orbit** is a nonconstant periodic solution lying in $\mathbb{R}^2_+$. The equilibrium is **globally asymptotically stable** if it is asymptotically stable and every solution starting in $\mathbb{R}^2_+$ converges to it.

**Proposition.** (Global stability.) Let $a_i = \min_k a_k$ and $b_j = \min_k b_k$ (indices mod 4). If neither $a_i < a_{i+3} < a_{i+1} < a_{i+2}$ nor $b_j < b_{j+3} < b_{j+1} < b_{j+2}$ holds, there is no periodic orbit and the unique positive equilibrium is globally asymptotically stable for every choice of rate constants.

## Expansion

The Dulac function $h = x^{-\alpha}y^{-\beta}$, with real parameters $\alpha, \beta$, gives for the divergence $\operatorname{div}(hf, hg) = \partial_x(hf) + \partial_y(hg)$

$$\frac{\operatorname{div}(hf, hg)}{h} = \sum_{i=1}^4 (\alpha - a_i)(a_i - a_{i+1})\kappa_i x^{a_i - 1}y^{b_i} + \sum_{i=1}^4 (\beta - b_i)(b_i - b_{i+1})\kappa_i x^{a_i}y^{b_i - 1},$$

and the ordering conditions are exactly those under which $\alpha, \beta$ can be chosen to make every coefficient nonpositive and some negative.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Quadrangle permanence and trace stability test](quadrangle-permanence-and-trace-stability-test.md)

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- B. Boros, J. Hofbauer, "Oscillations in planar deficiency-one mass-action systems", Journal of Dynamics and Differential Equations (2024), Section 3.3, Proposition 1, <https://doi.org/10.1007/s10884-021-10051-z>, PMCID PMC10901957.
