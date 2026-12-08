# Equicontinuous slopes give equidifferentiability

Let $X$ be a set and $f : X \times [0,1] \to \mathbb{R}$ with $f(x,\cdot)$ differentiable on $[0,1]$ for every $x \in X$, with derivative $f_t(x,t)$. If the family $\{f_t(x,\cdot)\}_{x \in X}$ is equicontinuous at every point of $[0,1]$, then the family $\{f(x,\cdot)\}_{x \in X}$ is [equidifferentiable](directional-derivatives-of-the-value-function-under-equidifferentiability.md) at every $t \in [0,1]$: the difference quotients $(f(x,t') - f(x,t))/(t' - t)$ converge to $f_t(x,t)$ uniformly in $x \in X$ as $t' \to t$.

## Proof sketch

By the mean value theorem, $(f(x,t') - f(x,t))/(t' - t) = f_t(x,s)$ for some $s$ between $t$ and $t'$; equicontinuity of the slopes at $t$ makes $|f_t(x,s) - f_t(x,t)|$ small uniformly in $x$ once $|t' - t|$ is small.

## Depends on

- [Directional derivatives of the value function under equidifferentiability](directional-derivatives-of-the-value-function-under-equidifferentiability.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Equicontinuous set of functions into a uniform space](../../../../Topology/uniform-spaces/equicontinuity.md)

## Proof depends on

- [Mean value theorem for real functions](../mean-value-theorem.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 2, the paragraph after the definition of equidifferentiability (p. 587).
