# Two explicit inverses for convolution with the decaying exponential

Let the unknown $u$ belong to $L^2(\mathbb R)$ and write $(Ku)(x)=\int_{\mathbb R}e^{-|x-y|}u(y)\,dy$. The following equations have the indicated unique solutions up to equality almost everywhere:

| Equation | Solution |
| --- | --- |
| $\tfrac12 Ku(x)=e^{-x^2/2}$ | $u(x)=(2-x^2)e^{-x^2/2}$ |
| $Ku(x)=xe^{-\lvert x\rvert}$ | $u(x)=\operatorname{sgn}(x)e^{-\lvert x\rvert}$ |

In the second row the value of the unknown at zero does not affect the integral. Both equations for the output hold at every real $x$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the unknown is a square-integrable equivalence class.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Radial Green kernel of the free resolvent](radial-green-kernel-of-the-free-resolvent.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- Integration by parts, applied twice, for functions twice continuously differentiable on a closed interval (one-sided derivatives at the endpoints).
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for Lebesgue measure on the line.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md), for $p=2$ on $\mathbb R$.
- The sign function $\operatorname{sgn}$ on $\mathbb R\setminus\{0\}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 5.3, Problem 10(a,h), printed p. 208: the two integral equations, kernel and constants included, are posed there as an exercise.

The main result is derived here.
