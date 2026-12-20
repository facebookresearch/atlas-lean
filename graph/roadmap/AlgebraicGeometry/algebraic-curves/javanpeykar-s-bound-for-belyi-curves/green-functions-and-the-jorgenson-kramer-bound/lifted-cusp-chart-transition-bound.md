# Transition derivative bound for lifted cusp charts

**Lemma (Javanpeykar, proof of Theorem 3.4.5, p. 111).** Let $\pi\colon Y\to X(2)$ be a Belyi cover of degree $d$, with $Y$ of positive genus. For a cusp $y$ above $\kappa$, let $(V_y,w_y)$ be the lifted unit-disc chart, so that $w_y^{e_y}=z_\kappa\circ\pi$, where $e_y$ is the ramification index and $(B_\kappa,z_\kappa)$ is the base cusp chart. If $y$ and $y'$ lie above distinct base cusps $\kappa$ and $\kappa'$, then on $V_y\cap V_{y'}$,

$$\left|\frac{dw_y}{dw_{y'}}\right|\le 4d\exp(3\pi).$$

The chain rule applied to the two power-coordinate identities gives the pointwise estimate

$$\left|\frac{dw_y}{dw_{y'}}\right|\le \frac{d}{|w_y|^{e_y-1}}\left|\frac{dz_\kappa}{dz_{\kappa'}}\circ\pi\right|.$$

Here the factor $d$ bounds the ramification index at $y'$, and $|w_{y'}|^{e_{y'}-1}\le 1$. On the overlap, $|w_y|^{e_y-1}\ge |w_y|^{e_y}=|z_\kappa\circ\pi|$. The proof of Theorem 3.4.5 uses $|z_\kappa|>\exp(-3\pi/2)$ on the overlap of the distinct base charts. Combining this with Lemma 3.4.1 gives the stated bound.

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)

## Proof depends on

- [Transition derivative bound for cusp charts of $X(2)$](x2-cusp-chart-transition-bound.md)

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, proof of Theorem 3.4.5, p. 111; Lemma 3.4.1, p. 108.
