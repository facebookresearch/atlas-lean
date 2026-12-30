# Anisotropic estimate away from the radial sink

Use the [semiclassically absorbed Anosov lift](semiclassical-absorption-for-anosov-lifts.md) $P_{h,Q}(\mu)=-ih\mathbf X-ih\mu-iQ$ on $H_h^m(M;\mathcal E)$, with orders $m_u\le 0\le m_s$ at the unstable and stable conormal directions, respectively. Write $L_u=\kappa(E_u^*\setminus 0)$ for the radial sink at fiber infinity.

Assume $M$ is nonempty and $\mathcal E$ has finite positive rank. For the [transport thresholds](transport-thresholds-for-anosov-lifts.md) $r_u(m_u),r_s(m_s)$, fix a compact set $\Omega\subset\{\mu\in\mathbb C:\operatorname{Re}\mu>\max(r_u(m_u),r_s(m_s))\}$.

**Lemma.** If $A\in\Psi_h^0(M;\operatorname{End}\mathcal E)$ and $\mathrm{WF}_h(A)\cap L_u=\varnothing$, then for every real $N$, uniformly for sufficiently small $h>0$, $\mu\in\Omega$ and $u\in C^\infty(M;\mathcal E)$,

$$
\|Au\|_{H_h^m}\le Ch^{-1}\|P_{h,Q}(\mu)u\|_{H_h^m}
  +O(h^\infty)\|u\|_{H_h^{-N}}.
$$

**Planned prerequisite.** The radial source bound near $\kappa(E_s^*\setminus 0)$ must apply to $P_{h,Q}(\mu)$ on bundle sections, with loss $h^{-1}$ uniform for $\mu\in\Omega$ and small $h$.

## Depends on

- [Semiclassical absorption for Anosov lifts](semiclassical-absorption-for-anosov-lifts.md)
- [Transport thresholds for Anosov lifts](transport-thresholds-for-anosov-lifts.md)
- [Anosov characteristics and the zero section](anosov-characteristics-and-the-zero-section.md)

## Proof depends on

- [Anosov characteristics and the zero section](anosov-characteristics-and-the-zero-section.md)
- [Weighted elliptic estimate for the absorbed Anosov lift](absorbed-anosov-elliptic-estimate.md)
- [Weighted forward propagation for the absorbed Anosov lift](absorbed-anosov-forward-propagation.md)

## Sources

- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), §4.2, (4.10)–(4.11) and the conventions following Lemma 4.1; §4.2.3, Lemma 4.4, (4.17) (radial source input); §4.2.4, Lemma 4.6 and (4.33)–(4.36).
