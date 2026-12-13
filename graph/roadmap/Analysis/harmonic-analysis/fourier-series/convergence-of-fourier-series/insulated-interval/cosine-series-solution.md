# Cosine-series solution of the insulated heat problem

Let a wire of length $L>0$ have constant diffusivity $\kappa>0$. Let $f:[0,L]\to\mathbb R$ have cosine coefficients $a_n$ as in the definition of $U_f$. Assume its cosine series represents $f$ at every interior point, that is, for $0<x<L$ and $q_n=n\pi/L$,

$$
f(x)=\frac{a_0}{2}+\sum_{n=1}^{\infty}a_n\cos(q_n x).
$$

The cosine-series temperature field $U_f$ solves the heat equation $u_t=\kappa u_{xx}$ in the interior for $t>0$, with zero spatial derivative at both endpoints for $t>0$ and $U_f(x,0)=f(x)$ for $0<x<L$.

## Depends on

- [Heat problem on an interval with insulated ends](insulated-interval-heat-problem.md)
- [Cosine-series temperature field on an interval](cosine-series-temperature-field.md)

## Proof depends on

- [Separated cosine modes for insulated heat flow](separated-cosine-modes.md)
- [Interchange of limits and derivatives on a closed interval](../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-within-at-of-tendsto-uniformly.md): applies to partial sums once the requisite uniform convergence of derivatives is established.

## Expansion

Attach estimates for the differentiated partial sums that justify the infinite superposition at positive times. Lebl, §4.6.3, p. 239, writes the superposition; the source does not state such estimates.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.4.2, Theorem 4.4.1, p. 220 (cosine coefficient convention); §4.6.3, pp. 238–239 (insulated ends, cosine expansion of the data and solution by superposition).
