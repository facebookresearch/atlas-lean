# Lieb–Thirring eigenvalue moment inequalities

The Riesz means $\sum_j |E_j|^\gamma$ of the negative eigenvalues of a Schrödinger operator $-\Delta + V$ on $L^2(\mathbb{R}^d)$ are bounded by $L_{\gamma, d} \int_{\mathbb{R}^d} V_-(x)^{\gamma + d/2}\,dx$ in the optimal $(\gamma, d)$ regime.

Let $d \ge 1$, let $V : \mathbb{R}^d \to \mathbb{R}$ be measurable, and write $V_-(x) = \max(-V(x), 0)$ for its negative part. Assume the exponent $\gamma$ lies in the admissible Lieb–Thirring regime:

1. $\gamma \ge \frac{1}{2}$ when $d = 1$;
2. $\gamma > 0$ when $d = 2$;
3. $\gamma > 0$ when $d \ge 3$; the case $\gamma = 0$ is the [Cwikel–Lieb–Rozenblum bound](cwikel-lieb-rozenblum-bound.md).

Assume $V_- \in L^{\gamma + d/2}(\mathbb{R}^d)$ and $V_+ = \max(V, 0) \in L^1_{\mathrm{loc}}(\mathbb{R}^d)$, so that $H = -\Delta + V$ is defined as a semibounded self-adjoint operator via its closed quadratic form (with discrete negative eigenvalues $E_1 \le E_2 \le \dots < 0$, counted with multiplicity).

**Theorem (Lieb–Thirring eigenvalue moment inequality).** For every admissible pair $(\gamma, d)$ above, there exists a finite universal constant $L_{\gamma, d} > 0$, independent of $V$, such that

$$
\sum_{E_j < 0} |E_j|^\gamma \le L_{\gamma, d} \int_{\mathbb{R}^d} V_-(x)^{\gamma + d/2}\,dx.
$$

For $\gamma = 1$, this bound is dual via Legendre transformation to the Lieb–Thirring kinetic energy inequality for orthonormal families in $L^2(\mathbb{R}^d)$. The sharp constant equals the semiclassical phase-space constant

$$
L^{\mathrm{cl}}_{\gamma, d} = (2\pi)^{-d} \int_{\mathbb{R}^d} (1 - |\xi|^2)_+^\gamma\,d\xi
$$

for all $\gamma \ge \frac{3}{2}$ in every dimension $d \ge 1$ (Laptev–Weidl 2000), whereas $L_{1/2, 1} = \frac{1}{2} = 2 L^{\mathrm{cl}}_{1/2, 1}$ (Hundertmark–Lieb–Thomas 1998).

## Depends on

- [Representation of a densely defined closed nonnegative form](../../../Analysis/operator-theory/spectral-theory/closed-nonnegative-form-representation.md)

## Proof depends on

- [Lieb–Thirring kinetic energy inequality](../../../Analysis/function-spaces/lieb-thirring-kinetic.md)
- [Birman–Schwinger principle for negative eigenvalues](birman-schwinger-principle.md)

## Sources

- E. H. Lieb and W. Thirring, "Inequalities for the moments of the eigenvalues of the Schrödinger Hamiltonian and their relation to Sobolev inequalities", in *Studies in Mathematical Physics: Essays in Honor of Valentine Bargmann*, Princeton University Press, 1976, pp. 269–303. https://doi.org/10.1515/9781400868940-014, Theorem 1 and §§2–4 (eigenvalue moment inequalities and duality with the kinetic-energy bound).
- R. L. Frank, A. Laptev and T. Weidl, *Schrödinger Operators: Eigenvalues and Lieb–Thirring Inequalities*, Cambridge Studies in Advanced Mathematics 200, Cambridge University Press, 2022. https://doi.org/10.1017/9781009218436, Chapter 4, §4.6 (the Lieb–Thirring inequality).
