# First-rebirth equation for the snapping out resolvent

Let $\kappa,\alpha>0$. On $G=(-\infty,0^-]\cup[0^+,\infty)$ with distinct
origins, let $f$ be bounded, real and continuous, vanishing at infinity.
Write $u=G_\alpha f$ for the snapping out resolvent and
$v=G^{\mathrm{el}}_\alpha f$ for the elastic resolvent on the starting
side, both with parameter $\kappa$. Put

$$
\psi(y,\alpha)=\frac{\kappa}{\sqrt{2\alpha}+\kappa}e^{-\sqrt{2\alpha}y}
\qquad (y\ge 0).
$$

Then, for every $x\in G$, including either origin,

$$
u(x)=v(x)+\frac{\psi(|x|,\alpha)}{2}\bigl(u(0^+)+u(0^-)\bigr).
$$

## Expansion

- For the elastic motion started at $y\ge0$, prove the killing-time
  transform $\mathbb E_y[e^{-\alpha\zeta}]=\psi(y,\alpha)$ with the
  symmetric local time of §2. Equation (6) states the transform without
  the inverse-local-time calculation. Match the normalization and handle
  the initial trip to the boundary when $y>0$.
- Justify the split of the occupation integral at the first killing time.
  Use the strong Markov property and the equal probabilities of rebirth
  at the two origins to identify the continuation term in (8).

## Depends on

- [Discounted occupation for the elastic and snapping out processes](discounted-occupation-before-and-after-rebirth.md)
- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)
- [Snapping out Brownian motion](snapping-out-brownian-motion.md)

## Proof depends on

- [Strong Markov property of elastic Brownian motion](elastic-brownian-motion-strong-markov-property.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/inverse-local-time-as-half-stable-subordinator.md)

## Sources

- Antoine Lejay, [*The snapping out Brownian motion*](https://arxiv.org/abs/1606.08230v1), IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §2, pp. 4–5, (6)–(7); §4, Definition 1, p. 6, and proof of Proposition 1, p. 7, (8).
