# Cosine-series solution of the insulated heat problem

Let a wire of length $L>0$ have constant diffusivity $\kappa>0$. Suppose that its initial temperature $f$ is represented at each $0<x<L$ by its cosine series, with coefficients $a_n$ and wavenumbers $q_n=n\pi/L$:

$$
f(x)=\frac{a_0}{2}+\sum_{n=1}^{\infty}a_n\cos(q_n x).
$$

The cosine-series temperature field $U_f$ solves the heat equation $u_t=\kappa u_{xx}$ in the interior for $t>0$, with zero spatial derivative at both endpoints for $t>0$ and $U_f(x,0)=f(x)$ for $0<x<L$.

## Depends on

- [Heat problem on an interval with insulated ends](insulated-interval-heat-problem.md)
- [Cosine-series temperature field on an interval](cosine-series-temperature-field.md)

## Proof depends on

- [Separated cosine modes for insulated heat flow](separated-cosine-modes.md)

## Expansion

Justify passing from finite superposition to the infinite cosine series and differentiating it for positive times in the construction of Lebl, §4.6.3, p. 239.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.4.2, Theorem 4.4.1, p. 220 (cosine coefficient convention); §4.6.3, pp. 238–239 (insulated ends, cosine expansion of the data and solution by superposition).
