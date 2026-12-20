# Resolvent equation and interface conditions of snapping out Brownian motion

Let $G=(-\infty,0^-]\cup[0^+,\infty)$, with $0^-$ and $0^+$ distinct, and fix $\kappa>0$. Let $X$ be a [snapping out Brownian motion](snapping-out-brownian-motion.md) on $G$ with parameter $\kappa$, and let $(G_\alpha)_{\alpha>0}$ be its resolvent family, $G_\alpha f(x)=\mathbb E_x\bigl[\int_0^{\infty}e^{-\alpha s}f(X_s)\,ds\bigr]$ for $x\in G$.

For every $\alpha>0$ and every bounded continuous function $f$ on $G$ vanishing at infinity, put $u=G_\alpha f$. Write $\Delta u=u''$ and $\nabla u=u'$ on each half-line of $G$, with one-sided values at $0^-$ and $0^+$. Then $u$ satisfies

$$
\left(\alpha-\frac12\Delta\right)u(x)=f(x)
\qquad\text{for }x\in G,
$$

$$
\nabla u(0^+)=\nabla u(0^-),
$$

$$
\frac{\kappa}{2}\bigl(u(0^+)-u(0^-)\bigr)=\nabla u(0).
$$

Here $\nabla u(0)$ denotes the common boundary value in the preceding equality.

## Depends on

- [Snapping out Brownian motion](snapping-out-brownian-motion.md)

## Proof depends on

- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)
- [Strong Markov property of elastic Brownian motion](elastic-brownian-motion-strong-markov-property.md)

## Expansion

- Prove that the killing time $\zeta=\inf\{t>0:L_t\geq\xi\}$ of elastic Brownian motion started at $x\geq0$ satisfies $\mathbb E_x[e^{-\alpha\zeta}]=\frac{\kappa}{\sqrt{2\alpha}+\kappa}e^{-\sqrt{2\alpha}x}$ for every $\alpha>0$ (stated without proof in Lejay, 2016, Section 2, the display defining $\psi(x,\alpha)$).
- Prove that, with $G^{\mathrm{el}}_\alpha$ the resolvent of elastic Brownian motion on the half-line of $x$ and $\psi(y,\alpha)=\frac{\kappa}{\sqrt{2\alpha}+\kappa}e^{-\sqrt{2\alpha}y}$, $G_\alpha f(x)=G^{\mathrm{el}}_\alpha f(x)+\frac12\psi(|x|,\alpha)\bigl(G_\alpha f(0^+)+G_\alpha f(0^-)\bigr)$ for $x\in G$ (stated without proof in Lejay, 2016, Section 4, proof of Proposition 1, first display).
- Prove that $\nabla G^{\mathrm{el}}_\alpha f(0^\pm)=\pm\kappa G^{\mathrm{el}}_\alpha f(0^\pm)$ (stated without proof in Lejay, 2016, Section 4, proof of Proposition 1).
- Prove that these three facts give the two interface conditions at $0^\pm$ and $(\alpha-\frac12\Delta)G_\alpha f=f$ on $G$ (Lejay, 2016, Section 4, proof of Proposition 1).

## Sources

- A. Lejay, "The snapping out Brownian motion", *The Annals of Applied Probability* 26 (2016), 1727–1742, <https://doi.org/10.1214/15-AAP1131>. Edition used: the IMS electronic reprint of the published article, arXiv:1606.08230v1. Locator: Section 4, Proposition 1.
