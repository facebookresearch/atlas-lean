# Resolvent of reflected Brownian motion

Let $B$ be a [standard real Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md), let $\alpha>0$, and let $f:[0,\infty)\to\mathbb R$ be bounded and continuous. For $x\ge0$ put

$$
G^{\mathrm{ref}}_\alpha f(x)=\mathbb E\Bigl[\int_0^\infty e^{-\alpha t}f(|x+B_t|)\,dt\Bigr],
$$

the resolvent of reflected Brownian motion $|x+B|$. Then $G^{\mathrm{ref}}_\alpha f$ is bounded and twice continuously differentiable on $[0,\infty)$, with one-sided derivatives at $0$, and

$$
\alpha\,G^{\mathrm{ref}}_\alpha f-\tfrac12\bigl(G^{\mathrm{ref}}_\alpha f\bigr)''=f\quad\text{on }[0,\infty),\qquad \bigl(G^{\mathrm{ref}}_\alpha f\bigr)'(0)=0 .
$$

## Depends on

- [Standard real Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)

## Proof depends on

- [Kac's resolvent Feynman–Kac formula for Brownian functionals](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/persistence-and-brownian-functionals/feynman-kac-for-brownian-functionals/feynman-kac-for-brownian-additive-functionals.md), with $V=0$, applied to the even extension of $f$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Antoine Lejay, [*The snapping out Brownian motion*](https://arxiv.org/abs/1606.08230v1), IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §2, p. 5, (6)–(7), and §4, proof of Proposition 1, pp. 7–8, as background.

The statement in this form and its proof are derived here.
