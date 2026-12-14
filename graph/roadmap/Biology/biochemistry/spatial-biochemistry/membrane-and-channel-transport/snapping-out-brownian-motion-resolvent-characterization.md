# Resolvent characterization of snapping out Brownian motion

Let $G=(-\infty,0^-]\cup[0^+,\infty)$, with $0^-$ and $0^+$ distinct, and fix $\kappa>0$. Let $X$ be a [snapping out Brownian motion](snapping-out-brownian-motion.md) on $G$ with parameter $\kappa$, and let $(G_\alpha)_{\alpha>0}$ be its resolvent family.

**Proposition.** For every $\alpha>0$ and every bounded continuous function $f$ on $G$ vanishing at infinity, put $u=G_\alpha f$. Write $\Delta u=u''$ and $\nabla u=u'$ on each half-line of $G$, with one-sided values at $0^-$ and $0^+$. Then $u$ satisfies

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

- The strong Markov property in the [snapping out Brownian motion definition](snapping-out-brownian-motion.md).
- The resolvent computation in Lejay, Section 4, the proof of Proposition 1.

## Expansion

Define the resolvent family $(G_\alpha)_{\alpha>0}$ of $X$ used above, and state the regularity and boundary-derivative conventions used in Proposition 1. State each step of its resolvent computation and any cited results used by that computation.

Resolve the construction dependencies recorded on the snapping out Brownian motion page, including the cited piecing-out theorem.

## Sources

- A. Lejay, "The snapping out Brownian motion", *The Annals of Applied Probability* 26 (2016), 1727–1742, <https://doi.org/10.1214/15-AAP1131>. Edition used: the IMS electronic reprint of the published article, arXiv:1606.08230v1. Locator: Section 4, Proposition 1.
