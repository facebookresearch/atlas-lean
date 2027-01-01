# The elastic resolvent and its boundary condition

Let $\kappa>0$ and $\alpha>0$, let $f:[0,\infty)\to\mathbb R$ be bounded and continuous, and let $Z$ be [elastic Brownian motion](elastic-brownian-motion-on-a-half-line.md) with parameter $\kappa$ on $[0,\infty)$, started at $x$, with killing time $\zeta=\inf\{t>0:L_t\ge\xi\}$, and let

$$
v(x)=\mathbb E_x\Bigl[\int_0^\zeta e^{-\alpha s}f(Z_s)\,ds\Bigr]\qquad(x\ge0),
$$

where the integral converges absolutely, as $f$ is bounded and $\alpha>0$. For $f$ vanishing at infinity this is the elastic resolvent $G^{\mathrm{el}}_\alpha f$ of the page on [discounted occupation](discounted-occupation-before-and-after-rebirth.md). With the [reflected resolvent](resolvent-of-reflected-brownian-motion.md) $G^{\mathrm{ref}}_\alpha f$ and $\psi$ as on the page on the [killing time](killing-time-transform-of-elastic-brownian-motion.md),

$$
v(x)=G^{\mathrm{ref}}_\alpha f(x)-\psi(x,\alpha)\,G^{\mathrm{ref}}_\alpha f(0)\qquad(x\ge0).
$$

Consequently $v$ is twice continuously differentiable on $[0,\infty)$, with one-sided derivatives at $0$, and

$$
\alpha v-\tfrac12 v''=f\quad\text{on }[0,\infty),\qquad v'(0)=\kappa\,v(0).
$$

For the elastic motion reflected into $(-\infty,0]$, whose resolvent is $x\mapsto v_-(-x)$ with $v_-$ the resolvent above for $y\mapsto f(-y)$, the same equation holds on $(-\infty,0]$, and the derivative in the increasing coordinate at the origin is $-\kappa$ times the value there.

## Depends on

- [Discounted occupation for the elastic and snapping out processes](discounted-occupation-before-and-after-rebirth.md)
- [Resolvent of reflected Brownian motion](resolvent-of-reflected-brownian-motion.md)
- [Laplace transform of the killing time of elastic Brownian motion](killing-time-transform-of-elastic-brownian-motion.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md), at the local-time stopping time for each fixed threshold, followed by integration over the independent threshold
- [Resolvent of reflected Brownian motion](resolvent-of-reflected-brownian-motion.md)
- [Laplace transform of the killing time of elastic Brownian motion](killing-time-transform-of-elastic-brownian-motion.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Antoine Lejay, [*The snapping out Brownian motion*](https://arxiv.org/abs/1606.08230v1), IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §2, p. 5, (6)–(7), and §4, proof of Proposition 1, pp. 7–8, as background.

The statement in this form and its proof are derived here.
