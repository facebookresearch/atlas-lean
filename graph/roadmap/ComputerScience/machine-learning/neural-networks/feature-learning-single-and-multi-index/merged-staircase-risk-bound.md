# Risk lower bound outside the merged staircase

Let $P\ge1$ be an integer and $h:\{-1,1\}^P\to\mathbb R$ a target without the merged-staircase property. For $S\subseteq[P]=\{1,\ldots,P\}$ and uniform $z\in\{-1,1\}^P$, put

$$
\chi_S(z)=\prod_{i\in S}z_i,\qquad
\widehat h(S)=\mathbb E_z[h(z)\chi_S(z)],\qquad
\mathcal S=\{S\subseteq[P]:\widehat h(S)\ne0\}.
$$

Let $\mathcal A$ be the largest subfamily of $\mathcal S$ admitting an ordering in which each set introduces at most one coordinate not in the preceding sets. Write $\Omega=[P]\setminus\bigcup_{S\in\mathcal A}S$.

Consider the continuous dimension-free dynamics with law $\rho_t$ starting from zero signal weights, output law $\mu_a$ and radial coordinate $(\int w^2\,d\mu_w(w))^{1/2}$. Take any penalties $\lambda_a,\lambda_w\ge0$ and layer schedules $\xi^a,\xi^w:[0,\infty)\to[0,\infty)$ that are bounded and Lipschitz on every finite interval $[0,T]$ as in A3′. Then the signal weights $u_{t,i}$ for $i\in\Omega$ remain zero. At every $t\ge0$ the prediction $F_{\rho_t}$ has zero Fourier coefficient on each $S\in\mathcal S\setminus\mathcal A$, and the test error satisfies

$$
\inf_{t\ge0} R(\rho_t)\ \ge\sum_{S\in\mathcal S\setminus\mathcal A}\widehat h(S)^2>0.
$$

The bound is uniform over the activation and initial laws allowed in the dynamics.

## Depends on

- [Merged-staircase property for sparse multi-index functions](merged-staircase-property.md)
- [Continuous dimension-free dynamics for sparse Boolean targets](boolean-dimension-free-dynamics.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Parseval's identity on the Boolean cube](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/expect-sq-eq-sum-bool-fourier-coeff-sq.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Section 1.1, Definitions 1 and 2, Section 3, A3′ and Theorem 7, and Appendix B.2.3, PDF pages 28 and 29. <https://proceedings.mlr.press/v178/abbe22a.html>
