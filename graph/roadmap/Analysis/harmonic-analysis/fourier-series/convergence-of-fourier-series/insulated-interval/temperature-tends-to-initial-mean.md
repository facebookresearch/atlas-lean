# The temperature of an insulated wire tends to its initial mean

Let a wire of length $L>0$ and constant thermal diffusivity $\kappa>0$ be insulated along its length and at both ends. Let $f:[0,L]\to\mathbb R$ be its Lebesgue integrable initial temperature. For integers $n\ge 0$, put

$$
q_n=\frac{n\pi}{L},\qquad a_n=\frac{2}{L}\int_0^L f(s)\cos(q_n s)\,ds.
$$

Assume the cosine series represents $f$ at every interior point, in increasing order of frequency:

$$
f(x)=\frac{a_0}{2}+\sum_{n=1}^{\infty} a_n\cos(q_n x)\qquad(0<x<L).
$$

For $x\in[0,L]$ and $t>0$, write the cosine-series solution as

$$
u(x,t)=\frac{a_0}{2}+R_1(x,t),\qquad
R_1(x,t)=\sum_{n=1}^{\infty}a_n e^{-\kappa q_n^2t}\cos(q_n x).
$$

Then for each fixed $x\in[0,L]$, including both endpoints,

$$
\lim_{t\to\infty} u(x,t)=\frac{1}{L}\int_0^L f(s)\,ds.
$$

## Depends on

- [Heat problem on an interval with insulated ends](insulated-interval-heat-problem.md)
- [Cosine-series temperature field on an interval](cosine-series-temperature-field.md)
- [Uniform tail bound for the cosine heat series](cosine-heat-series-tail.md): the positive-frequency tail $R_1$ and its convergence for $t>0$.
- [Cosine coefficient of a cable profile](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/mode-coeff.md)
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Cosine-series solution of the insulated heat problem](heat-flow-from-the-cosine-series-of-the-data.md)
- [The zeroth sealed-end mode is the constant 1](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/cos-mode-zero-mode.md)
- [Decaying exponential tends to zero](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md)
- [Squeeze theorem for limits in an order topology](../../../../sequences-and-series/limits-of-real-sequences/squeeze.md)

## Expansion

Record the zero-mode normalisation and the large-time decay estimate for the full positive-frequency tail, uniformly up to the endpoints.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.6.3, p. 239 (cosine-series solution) and p. 240, final two paragraphs (the surviving constant is the initial mean at every position).
