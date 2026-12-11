# Ranges of the two Robin root functions

For $z>0$, write $\tanh z=(e^{2z}-1)/(e^{2z}+1)$ and $\coth z=1/\tanh z$. The functions $z\mapsto z\tanh z$ and $z\mapsto z\coth z$ are strictly increasing. The first has range $(0,\infty)$ and the second $(1,\infty)$: their respective limits as $z\downarrow0$ are $0$ and $1$, and both tend to infinity as $z\to\infty$. These lower endpoints are not attained for any positive $z$.

## Proof depends on

- [Derivative of the hyperbolic tangent](../../../../special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): the expansions at zero give $\sinh z/z\to1$ and $\cosh z\to1$; the positive higher terms in $\sinh(2z)$ give $\sinh(2z)>2z$ for $z>0$.
- [Decaying exponential tends to zero](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): the exponential formulas give $\tanh z,\coth z\to1$ at infinity.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-theorem.md): the derivative of $z\coth z$ has numerator $\sinh z\cosh z-z>0$ and denominator $\sinh^2 z$.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=178), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.A, pp. 168–169, monotonicity and lower limiting values after (4.A.36)–(4.A.37), followed by the two positive-root criteria.
