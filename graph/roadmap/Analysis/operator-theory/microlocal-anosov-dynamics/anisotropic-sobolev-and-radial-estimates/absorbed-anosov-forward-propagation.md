# Weighted forward propagation for the absorbed Anosov lift

Let $P_{h,Q}(\mu)=-ih\mathbf X-ih\mu-iQ$ be the [absorbed lift](semiclassical-absorption-for-anosov-lifts.md) on $H_h^m(M;\mathcal E)$. Fix a compact $\Omega\subset\mathbb C$ such that $\operatorname{Re}\mu>\max\{r_u(m_u),r_s(m_s)\}$ for every $\mu\in\Omega$, with the [transport thresholds](transport-thresholds-for-anosov-lifts.md) at the two endpoint orders. Let $\Phi_t=e^{tH_p}$ be the Hamiltonian flow of $p(x,\xi)=\xi(X(x))$ on the fiber-radial compactification $\overline{T^*M}$.

**Lemma.** Let $A,B,B_1\in\Psi_h^0(M;\operatorname{End}\mathcal E)$. Assume that for every $\rho\in\mathrm{WF}_h(A)$ there exists a time $T\ge 0$ such that

$$
\Phi_{-T}(\rho)\in\operatorname{ell}_h(B),\qquad
\Phi_{-t}(\rho)\in\operatorname{ell}_h(B_1)\quad(0\le t\le T).
$$

Then for every real $N$, uniformly for sufficiently small $h>0$, $\mu\in\Omega$ and $u\in C^\infty(M;\mathcal E)$,

$$
\|Au\|_{H_h^m}\le C\|Bu\|_{H_h^m}+Ch^{-1}\|B_1P_{h,Q}(\mu)u\|_{H_h^m}
+O(h^\infty)\|u\|_{H_h^{-N}}.
$$

## Depends on

- [Semiclassical absorption for Anosov lifts](semiclassical-absorption-for-anosov-lifts.md)
- [Transport thresholds for Anosov lifts](transport-thresholds-for-anosov-lifts.md)
- [Anosov characteristics and the zero section](anosov-characteristics-and-the-zero-section.md)

## Proof depends on

- [Positive-commutator microlocal Sobolev propagation estimate](../../fourier-integral-operators/positive-commutator-microlocal-energy-estimate.md)
- [Semiclassical composition and Moyal commutator expansion](../../semiclassical-analysis/semiclassical-composition-and-moyal-commutator.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](../../semiclassical-analysis/semiclassical-calderon-vaillancourt-and-garding.md)

## Sources

- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), §§3.2.1, 4.1.2, §4.2, conventions after Lemma 4.1, and §4.2.2, Lemma 4.3.
