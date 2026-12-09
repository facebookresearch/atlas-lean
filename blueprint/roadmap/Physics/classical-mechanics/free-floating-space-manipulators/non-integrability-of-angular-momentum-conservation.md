# Non-integrability of angular momentum conservation for spatial free-floating manipulators

In contrast to linear momentum conservation, the zero-angular-momentum Pfaffian constraint $\omega_0^{(0)} + A(\theta)\dot\theta = 0$ on $\mathrm{SO}(3) \times \mathcal{Q}_m$ is nonholonomic whenever the curvature 2-form $F = dA + [A, A]$ of the mechanical connection $A(\theta) = \tilde H_\omega(\theta)^{-1}\tilde H_{\omega m}(\theta)$ does not vanish identically.

Consider the reduced zero-momentum ($P_0 = 0$, $L_O = 0$) angular-momentum constraint of a free-floating space manipulator on $\mathrm{SO}(3) \times \mathcal{Q}_m$ ($n = \dim\mathcal{Q}_m \ge 2$):

$$
\omega_0^{(0)} + A(\theta)\,\dot\theta = 0, \qquad A(\theta) = \tilde H_\omega(\theta)^{-1} \tilde H_{\omega m}(\theta) \in \mathbb{R}^{3 \times n},
$$

where $\omega_0^{(0)} = (R_0^\top \dot R_0)^\vee \in \mathfrak{so}(3) \cong \mathbb{R}^3$ is the base body angular velocity. Writing $a_j(\theta) \in \mathbb{R}^3$ for the $j$-th column of $A(\theta)$ ($j = 1, \dots, n$), the admissible velocity distribution $\Delta \subset T(\mathrm{SO}(3) \times \mathcal{Q}_m)$ is spanned by the $n$ horizontal-lift vector fields

$$
X_j(R_0, \theta) = \Bigl(-R_0\bigl[a_j(\theta)\bigr]_\times,\; e_j\Bigr) \qquad (j = 1, \dots, n).
$$

**Theorem (Frobenius non-integrability of zero angular momentum).**
1. **Lie bracket and curvature 2-form.** For every pair of joint indices $1 \le j, k \le n$, the Lie bracket of the horizontal lifts $X_j$ and $X_k$ is purely vertical (pure base angular velocity with zero joint velocity):

$$
[X_j, X_k](R_0, \theta) = \Bigl(-R_0\bigl[F_{jk}(\theta)\bigr]_\times,\; 0\Bigr), \qquad F_{jk}(\theta) = \frac{\partial a_k}{\partial \theta_j}(\theta) - \frac{\partial a_j}{\partial \theta_k}(\theta) - a_j(\theta) \times a_k(\theta) \in \mathbb{R}^3.
$$

2. **Necessary and sufficient nonholonomy criterion.** By the Frobenius integrability theorem, the zero-angular-momentum Pfaffian constraint $\omega_0^{(0)} + A(\theta)\dot\theta = 0$ is holonomic (integrable to a base-attitude function $R_0 = \Phi(\theta)$) if and only if $F_{jk}(\theta) \equiv 0$ identically on $\mathcal{Q}_m$ for all $j, k$. For $n = 1$, the distribution $\Delta$ is 1-dimensional and always integrable; for a planar manipulator with $n \ge 2$ links of generic nonzero inertias (where all joint axes are parallel so $a_j \times a_k \equiv 0$, yet $\partial_{\theta_j} a_k \neq \partial_{\theta_k} a_j$) and generically for spatial manipulators with $n \ge 2$ non-parallel joint axes, $F_{jk}(\theta) \not\equiv 0$ and the constraint is **nonholonomic**.

**Proof.** Compute $[X_j, X_k]$ on $\mathrm{SO}(3) \times \mathcal{Q}_m$. Because the $\theta$-components of $X_j$ and $X_k$ are the constant coordinate basis fields $e_j$ and $e_k$, their $\theta$-component bracket vanishes identically. On the $\mathrm{SO}(3)$ factor, differentiating $R_0 \mapsto -R_0 [a_k(\theta)]_\times$ along $X_j = (-R_0[a_j]_\times, e_j)$ gives $R_0 [a_j]_\times [a_k]_\times - R_0 [\partial_{\theta_j} a_k]_\times$; subtracting the swapped term and applying the $\mathfrak{so}(3)$ commutator identity $[[a_j]_\times, [a_k]_\times] = [a_j \times a_k]_\times$ yields

$$
[X_j, X_k]_{\mathrm{SO}(3)} = -R_0\Bigl[\frac{\partial a_k}{\partial\theta_j} - \frac{\partial a_j}{\partial\theta_k} - a_j \times a_k\Bigr]_\times = -R_0[F_{jk}(\theta)]_\times.
$$

Because $X_1, \dots, X_n$ span $\Delta$ and any nonzero vertical vector $(-R_0[v]_\times, 0)$ lies strictly outside $\Delta$, the distribution $\Delta$ is involutive ($[\Delta, \Delta] \subseteq \Delta$) if and only if $F_{jk} \equiv 0$ for all $j, k$. By Frobenius's theorem, $\Delta$ is integrable if and only if $F \equiv 0$.

## Depends on

- [Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics](../robot-dynamics-and-control/pfaffian-constraints-and-lagrange-dalembert-nonholonomic-dynamics.md)
- [Holonomic center-of-mass conservation and barycentric reduction of a space manipulator](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)

## Proof depends on

- [Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics](../robot-dynamics-and-control/pfaffian-constraints-and-lagrange-dalembert-nonholonomic-dynamics.md)
- [Holonomic center-of-mass conservation and barycentric reduction of a space manipulator](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)

## Sources

- Y. Nakamura and R. Mukherjee, *Nonholonomic path planning of space robots via a bidirectional approach*, IEEE Transactions on Robotics and Automation 7(4) (1991), 500–514, [doi:10.1109/70.86080](https://doi.org/10.1109/70.86080), Section III, Theorem 1 (Nonholonomy of angular momentum conservation).
- C. Fernandes, L. Gurvits, and Z. Li, *Near-optimal nonholonomic motion planning for a system of coupled rigid bodies*, IEEE Transactions on Automatic Control 39(3) (1994), 450–463, [doi:10.1109/9.280745](https://doi.org/10.1109/9.280745), Section II (Mechanical connection and curvature).
- R. Montgomery, *Isoholonomic problems and some applications*, Communications in Mathematical Physics 128(3) (1990), 565–592, [doi:10.1007/BF02096874](https://doi.org/10.1007/BF02096874), Section 2.
