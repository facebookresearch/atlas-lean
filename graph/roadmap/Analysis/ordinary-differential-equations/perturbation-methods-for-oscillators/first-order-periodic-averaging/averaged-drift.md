# Averaged drift in the two-time expansion

Let $n\ge1$ and let $f:\mathbb R^n\times\mathbb R\times\mathbb R\to\mathbb R^n$ be smooth and $2\pi$-periodic in its second argument. For $x'=\varepsilon f(x,t,\varepsilon)$, let $X:I\to\mathbb R^n$ be a $C^1$ leading profile in the slow time $s=\varepsilon t$, on an open real interval $I$.

At a fixed $s\in I$, consider the correction equation in the independent fast variable $t$:

$$
u'(t)+X'(s)=f(X(s),t,0).
$$

A differentiable $2\pi$-periodic solution $u:\mathbb R\to\mathbb R^n$ exists at each $s\in I$ if and only if the slow profile satisfies the averaged equation on $I$:

$$
X'(s)=\frac{1}{2\pi}\int_0^{2\pi} f(X(s),t,0)\,dt\qquad(s\in I).
$$

## Depends on

- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Derivative in one real variable](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Mean over one period in each coordinate](../../dependence-on-initial-data/period-mean.md)

## Proof depends on

- [Periodic primitives and vanishing mean](periodic-primitive.md)

## Sources

- John K. Hunter, [*Lecture Notes on Asymptotics*](https://www.math.ucdavis.edu/~hunter/asymptotics/ch6.pdf#page=10), University of California, Davis, Spring 2004, Chapter 5, §5.3, (5.1)–(5.2) and the solvability condition following Proposition 5.4, pp. 81–82.
