# Positive trace and trace class on a real Hilbert space

Let $H$ be a real Hilbert space and let $A:H\to H$ be a bounded positive operator.
Its extended positive trace is

$$
\operatorname{tr}_+(A)=
\sup\left\{\sum_{i=1}^{m}\langle Av_i,v_i\rangle:
m\in\mathbb N,\ (v_1,\ldots,v_m)\text{ is orthonormal in }H\right\}
\in[0,\infty].
$$

The empty family is permitted. A positive operator is trace class when
$\operatorname{tr}_+(A)<\infty$; its trace $\operatorname{tr}A$ is then that finite
nonnegative real number. This definition concerns positive operators on real
Hilbert spaces.

Positivity makes every finite sum nonnegative, and the empty family supplies zero.
In the zero Hilbert space the trace is zero. Divergent nonnegative sums retain the
value $\infty$.

The [diagonal trace formula](positive-diagonal-basis-trace.md) identifies this
intrinsic convention with the orthonormal-basis trace of the diagonal covariance
operators in Hairer's series construction in Proposition 4.17.

## Depends on

- [Real and complex Hilbert spaces](../../../../hilbert-spaces/hilbert-space.md)
- [Positive operators](../../../bounded-operators/positive-operator-hilbert.md)

## Sources

- Martin Hairer, *An Introduction to Stochastic PDEs*, lecture notes dated July 4,
  2023, [arXiv:0907.4178v2](https://arxiv.org/pdf/0907.4178v2), Gaussian Measure
  Theory, Proposition 4.17 and its proof, printed p. 23: positive symmetric
  operators on a real Hilbert space, the orthonormal-basis trace, and summable
  nonnegative eigenvalues. The finite-orthonormal supremum above is an intrinsic
  positive-trace convention; its diagonal comparison is proved on the linked page.
