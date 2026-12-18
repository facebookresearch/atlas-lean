# Orr's cost of complexity in Fisher's geometric model

In Fisher's geometric model with many traits, at a fixed scaled mutation size the chance that a mutation is beneficial tends to a constant but beneficial effects shrink in size as the number $n$ of traits grows, so the rate of fitness increase falls with $n$; Orr called this the cost of complexity.

Let phenotypes lie in $\mathbb{R}^n$ with log fitness $-\|z\|^2/2$, let the population be monomorphic at fixed distance $z > 0$ from the optimum, let mutations of size $r > 0$ have uniformly random direction and arrive at rate $NU$ per generation, and use the weak-effect fixation approximation in which a mutation of log-fitness effect $s$ fixes with probability $\min(2s, 1)$ if $s > 0$ and $0$ otherwise. Write $x = r\sqrt n/(2z)$.

**Theorem (Orr, 2000).** Under the hypotheses above, as $n \to \infty$ with $x$ fixed, $ns/(2z^2)$ converges in distribution to $-x^2 - x\xi$ with $\xi$ standard normal; hence the probability that a mutation is beneficial tends to $1 - \Phi(x)$, the substitution rate is $NU\,(4z^2/n)\,\mathbb{E}[(-x^2 - x\xi)_+](1 + o(1))$, and the expected log-fitness gain per generation is

$$
\mathbb{E}[\Delta\log w] = \frac{8NUz^4}{n^2}\,\mathbb{E}\big[(-x^2 - x\xi)_+^{2}\big]\,\big(1 + o(1)\big),
$$

so at any fixed scaled mutation size the rate of fitness increase is of order $n^{-2}$, decreasing faster than $1/n$, in line with Orr's conclusion that the rate of adaptation falls at least as fast as $1/n$. The cap at probability one affects only an event of vanishing probability.

## Depends on

- [Probability that a random mutation is beneficial](../../fisher-s-geometric-model-of-adaptation/beneficial-prob.md)

## Proof depends on

- [Probability that a random mutation is beneficial](../../fisher-s-geometric-model-of-adaptation/beneficial-prob.md)
- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fisher's geometric model, scaled mutation size and the Gaussian limit of mutation effects.
2. Weak-effect fixation approximation and the substitution rate.
3. Expected fitness gain at fixed scaled size and its $n^{-2}$ decline.

## Sources

- [H. A. Orr, *Adaptation and the cost of complexity*, Evolution 54 (2000), 13–20](https://doi.org/10.1111/j.0014-3820.2000.tb00002.x)
