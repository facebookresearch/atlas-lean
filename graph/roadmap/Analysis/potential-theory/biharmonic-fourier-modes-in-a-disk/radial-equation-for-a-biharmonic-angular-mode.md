# Radial equation for a biharmonic angular mode

For $0<r<a$ and $n\in\mathbb Z$, take $R\in C^4((0,a);\mathbb C)$ and write an angular mode as $u(r,\theta)=R(r)e^{in\theta}$. Set

$$L_n R=R''+r^{-1}R'-n^2r^{-2}R.$$

On $0<r<a$ one has $\Delta^2u=L_n(L_nR)e^{in\theta}$, so the biharmonic equation is $L_n(L_nR)=0$. The second application acts on the whole radial function $L_nR$, including its variable coefficients.

## Depends on

- [Biharmonic value and slope data on a circle](biharmonic-value-and-slope-data-on-a-circle.md)
- [Exponential characters are continuous](../../harmonic-analysis/fourier-series/exp-char-continuous.md)

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): two angular differentiations of $e^{in\theta}$ supply $-n^2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=254), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.B, Example 6.B.3, (6.B.23) and the radial Euler equation immediately below it, p. 244; §6.3.1, (6.3.3), p. 219.
