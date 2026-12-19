# Squared integral norm of a mixed-endpoint sine mode

For every integer $n\ge1$, put $y_n(s)=\sin((2n-1)s)$ on $[0,\pi/2]$. With unit weight the squared integral norm is

$$
\int_0^{\pi/2} y_n(s)^2\,ds=\frac{\pi}{4}.
$$

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Singular system of Volterra integration on an interval](../../../../operator-theory/integral-and-multiplication/volterra-operator/on-l2/singular-system-on-an-interval.md): the normalized output sine at index $n-1$ on this interval.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=280), sixth edition, version 6.12, §5.1.4, Example 5.1.4, p. 280, for the integral preceding the coefficient formula.
- [Mathlib, `integral_sin_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L498), for the unscaled sine integral on arbitrary real intervals.
