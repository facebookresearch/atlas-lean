# Analytic normal form on an extended resonant block

Let $H=h+\varepsilon f$ satisfy the steep analytic assumptions with $F=|f|_{U;r,s}>0$. The constants in the [extended block estimates](extended-block-separation.md) can be chosen so that the following also holds for every $0<\varepsilon<\varepsilon_0$ and every nonempty extended block $D=E_\Lambda$ of rank $1\le j<n$.

Write $d=\delta_\Lambda/M$ for the thickness around the drift planes, $K$ for the Fourier cutoff and $\gamma=\gamma_\Lambda$ for the divisor scale. Thus $|k\cdot\nabla h(I)|\ge\gamma/2$ on $D$ for all $k\notin\Lambda$ with $|k|_1\le K$. There is a real-analytic canonical transformation $\Phi:(I',\varphi')\mapsto(I,\varphi)$ from $D_{d/2}\times\mathbb T^n_{s/6}$ into $D_d\times\mathbb T^n_s$ such that

$$
H\circ\Phi=h+\varepsilon g+\varepsilon f_*,\qquad
g_k=0\ (k\notin\Lambda),\qquad |f_*|_{D;d/2,s/6}\le e^{-Ks/6} F.
$$

Here canonical means preserving $\sum_i dI_i\wedge d\varphi_i$. On real angles the action change satisfies $\|I-I'\|\le 8K\varepsilon F/\gamma$.

## Depends on

- [Analytic action–angle data and sum of Fourier suprema](analytic-action-angle-data.md)
- [Divisor bounds and separation for extended resonant blocks](extended-block-separation.md) for the common choice of parameters and domains.
- [Symplectic form and symplectomorphism](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)

## Proof depends on

- [Divisor estimates on the extended blocks](extended-block-separation.md) for the real-domain nonresonance hypothesis.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=22), [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x), §§1.C–2.2, (6)–(20), (26)–(31), (42)–(43); Lemma 2.2(ii), p. 15; proof of Lemma 3.1(ii), p. 22, (84)–(87) and the next estimate. These are the block-specific estimates, not the different widths and norm of the [finite normalization lemma](finite-resonant-normal-form.md).
