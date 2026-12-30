# Weighted elliptic estimate for the absorbed Anosov lift

Use the [absorbed family](semiclassical-absorption-for-anosov-lifts.md) $P_{h,Q}(\mu)=P_h-ih\mu-iQ$ on $H_h^m(M;\mathcal E)$, with $P_h=-ih\mathbf X$. Fix a compact $\Omega\subset\mathbb C$ with $\operatorname{Re}\mu>\max\{r_u(m_u),r_s(m_s)\}$ for every $\mu\in\Omega$, using the [transport thresholds](transport-thresholds-for-anosov-lifts.md) at the endpoint orders of $m$.

**Lemma.** Suppose $A\in\Psi_h^0(M;\operatorname{End}\mathcal E)$ satisfies

$$
\mathrm{WF}_h(A)\subset\operatorname{ell}_h(P_h)\cup\operatorname{ell}_h(Q).
$$

For every real $N$, uniformly for sufficiently small $h>0$, $\mu\in\Omega$ and $u\in C^\infty(M;\mathcal E)$,

$$
\|Au\|_{H_h^m}\le C\|P_{h,Q}(\mu)u\|_{H_h^m}+O(h^\infty)\|u\|_{H_h^{-N}}.
$$

## Depends on

- [Semiclassical absorption for Anosov lifts](semiclassical-absorption-for-anosov-lifts.md)
- [Transport thresholds for Anosov lifts](transport-thresholds-for-anosov-lifts.md)

## Proof depends on

- [Microlocal elliptic regularity](../../elliptic-pseudodifferential-operators/microlocal-elliptic-regularity.md)
- [Elliptic parametrix construction](../../elliptic-pseudodifferential-operators/elliptic-parametrix-construction.md)
- [Semiclassical composition and Moyal commutator expansion](../../semiclassical-analysis/semiclassical-composition-and-moyal-commutator.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](../../semiclassical-analysis/semiclassical-calderon-vaillancourt-and-garding.md)

## Sources

- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), §4.1.2, (4.6)–(4.9), §4.2, conventions after Lemma 4.1, and §4.2.1, Lemma 4.2, (4.14)–(4.16).
