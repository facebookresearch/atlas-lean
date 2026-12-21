# Interval mass of the Poisson kernel at small height

For real $s<t$, a center $w\in\mathbb R$ and $y>0$, the normalized Poisson mass of the interval is

$$K_y(w)=\frac1\pi\int_s^t\frac{y\,dx}{(x-w)^2+y^2}=\frac1\pi\left(\arctan\frac{t-w}{y}-\arctan\frac{s-w}{y}\right).$$

As $y\downarrow0$, its limit is one for $s<w<t$, one half for $w=s$ or $w=t$, and zero for $w$ outside $[s,t]$.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Arctangent integral](../../../cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md)
- [Change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=136), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, proof of Theorem 3.23, p. 124, arctangent evaluation and indicator limit immediately after (3.104)–(3.105).
- Pinned Mathlib: [integral_inv_one_add_sq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L355-L356 "integral_inv_one_add_sq") evaluates the unit-scale primitive; [Real.tendsto_arctan_atTop](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L192 "Real.tendsto_arctan_atTop") and [Real.tendsto_arctan_atBot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L195 "Real.tendsto_arctan_atBot") give the limits at the two ends of the line.
