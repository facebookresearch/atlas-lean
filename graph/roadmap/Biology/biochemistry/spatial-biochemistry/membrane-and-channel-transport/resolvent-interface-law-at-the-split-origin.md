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

## Expansion

- Prove that $\nabla G^{\mathrm{el}}_\alpha f(0^\pm)=\pm\kappa G^{\mathrm{el}}_\alpha f(0^\pm)$ (stated without proof in Lejay, 2016, Section 4, proof of Proposition 1).
- Derive the two interface conditions at $0^\pm$ from the
  [first-rebirth equation](first-rebirth-equation-for-the-resolvent.md),
  the exponential correction and the elastic derivative identity above. Establish
  $(\alpha-\frac12\Delta)G_\alpha f=f$ on $G$ (Lejay, 2016, §4, proof of Proposition 1).
- Use the sum and difference (10)–(11) on the
  [exponential correction page](exponential-correction-to-the-elastic-resolvent.md),
  with reflection exchanging the origins. Take the one-sided derivatives in the increasing real coordinate,
  not two inward derivatives. Justify the elastic resolvent equation on
  each side and the one-sided limits for the first and second derivatives.

## Depends on

- [Snapping out Brownian motion](snapping-out-brownian-motion.md)
- [Discounted occupation for the elastic and snapping out processes](discounted-occupation-before-and-after-rebirth.md)
- [A derivative vector at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)
- [Strong Markov property of elastic Brownian motion](elastic-brownian-motion-strong-markov-property.md)
- [First-rebirth equation for the snapping out resolvent](first-rebirth-equation-for-the-resolvent.md)
- [Exponential correction to the elastic resolvent](exponential-correction-to-the-elastic-resolvent.md)

## Sources

- Antoine Lejay, [*The snapping out Brownian motion*](https://arxiv.org/abs/1606.08230v1), IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §2, p. 5, (6)–(7); §4, Definition 1, p. 6, and Proposition 1 and its proof, pp. 7–8, (8)–(11) and the derivative identities below (11).
- Antoine Lejay, [*The snapping out Brownian motion*](https://doi.org/10.1214/15-AAP1131), *The Annals of Applied Probability* 26 (2016), no. 3, pp. 1727–1742, §4, Proposition 1 (not read; unverified).
