# Volterra integral equation with a convolution kernel

Let $f$ and $g$ be given real functions of nonnegative time. The Volterra integral equation of the second kind with forcing $f$ and convolution kernel $g$ asks for a function $x$ on the same half-line satisfying

$$
x(t)=f(t)+\int_0^t g(t-u)x(u)\,du\qquad(t\geq0).
$$

The integral is over past times $u$ up to $t$; its kernel depends on the elapsed time $t-u$.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.3.1, equation (6.2), p. 308 (one-sided convolution); §6.3.3, p. 311, opening display (equation for the unknown function).
