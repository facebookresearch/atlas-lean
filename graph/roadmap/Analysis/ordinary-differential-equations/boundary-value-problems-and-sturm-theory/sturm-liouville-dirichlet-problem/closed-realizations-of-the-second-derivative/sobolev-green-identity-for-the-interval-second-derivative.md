# Sobolev Green identity for the interval second derivative

Let $u,v\in H^2(0,1;\mathbb C)$ with no endpoint restrictions. In the inner product $\langle v,u\rangle=\int_0^1\overline v u$, the second weak derivative satisfies

$$
\langle v,u''\rangle-\langle v'',u\rangle=\bigl[\overline v\,u'-\overline{v'}\,u\bigr]_0^1.
$$

The bracket means the value at one minus the value at zero, with all endpoint entries interpreted as Sobolev traces.

## Depends on

- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): endpoint values of the functions and first derivatives.
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for smooth functions differentiate the product difference $\overline v\,u'-\overline{v'}\,u$ and integrate it; the mixed first-derivative terms cancel.
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): approximate both functions in $H^2$ by smooth functions up to the endpoints.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): convergence in $L^2$ of the functions and their second derivatives gives convergence of both integral pairings.
- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): apply the trace bound to each function and its first derivative in $H^1$ to pass all four endpoint entries to the limit.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=24), §10.2, (10.4) on p. 249 and Proposition 10.8, (10.6), on pp. 250–251; Example 10.10, pp. 251–252, gives the classical second-derivative case. Proposition 10.27, p. 267, extends the formula to $H^2$; Theorem 10.22, pp. 264–265, and Theorem 10.25, p. 266, give the approximation and endpoint convergence used in its proof.
