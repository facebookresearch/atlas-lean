# Selectivity fixed points of the adiabatic two-input BCM rule

For two orthonormal input patterns presented with positive probabilities, the adiabatic quadratic BCM dynamics has unstable zero and non-selective equilibria and two locally asymptotically stable maximally selective fixed points.

**Theorem.** Consider the adiabatic quadratic BCM rule ($v_0 > 0$, $\tau_w > 0$, $\theta_M = \mathbb{E}[v^2]/v_0$) driven by two orthonormal input vectors $u^{(1)}, u^{(2)} \in \mathbb{R}^2$ presented with probabilities $p_1, p_2 > 0$, $p_1 + p_2 = 1$. In response coordinates $v_k = w^\top u^{(k)}$ ($k = 1, 2$), the system reads

$$
\tau_w \dot{v}_k = p_k v_k\bigl(v_k - \theta_M(v)\bigr), \qquad \theta_M(v) = \frac{p_1 v_1^2 + p_2 v_2^2}{v_0}.
$$

Within the nonnegative orthant $v_1, v_2 \ge 0$, the system has exactly four equilibria:

1. the trivial equilibrium $(0, 0)$ (unstable to all small positive perturbations in the quadratic form, with zero linearization);
2. the non-selective equilibrium $(v_0, v_0)$ with $\theta_M = v_0$, which is a saddle with one negative and one strictly positive eigenvalue;
3. the two maximally selective equilibria $(v_0/p_1, 0)$ and $(0, v_0/p_2)$, each of which is locally asymptotically stable with strictly negative eigenvalues $(-v_0/\tau_w, -(p_2/p_1)v_0/\tau_w)$ and $(-(p_1/p_2)v_0/\tau_w, -v_0/\tau_w)$ respectively.

**Derivation.** At any equilibrium with $v_k > 0$, $v_k = \theta_M(v)$. If both $v_1, v_2 > 0$, then $v_1 = v_2 = \theta_M$ forces $\theta_M = (p_1 + p_2)\theta_M^2 / v_0 = \theta_M^2 / v_0$, so $v_1 = v_2 = v_0$. At $(v_0, v_0)$ the Jacobian determinant is $-p_1 p_2 v_0^2 / \tau_w^2 < 0$ (verified directly by expanding $\partial \dot{v}_j / \partial v_k$), proving a saddle point. If $v_1 > 0$ and $v_2 = 0$, then $v_1 = p_1 v_1^2 / v_0$ yields $v_1 = v_0/p_1$ and $\theta_M = v_0/p_1$; the Jacobian is upper-triangular with diagonal entries $-v_0/\tau_w < 0$ and $-p_2(v_0/p_1)/\tau_w < 0$.

## Expansion

Statement prerequisites:

- [Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model](bcm-sliding-threshold-plasticity-model.md)

Proof prerequisites:

- [Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model](bcm-sliding-threshold-plasticity-model.md)

## Sources

- E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron selectivity: orientation specificity and binocular interaction in visual cortex," *Journal of Neuroscience* 2(1) (1982), 32–48, §3. <https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982>
- G. C. Castellani, N. Intrator, H. Shouval, and L. N. Cooper, "Solutions of the BCM learning rule in a network of lateral interacting nonlinear neurons," *Network: Computation in Neural Systems* 10(2) (1999), 111–121. <https://doi.org/10.1088/0954-898X_10_2_001>
