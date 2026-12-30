# Multiplicative Mahler measure of a complex polynomial

For a polynomial $P\in\mathbb C[X]$, its **multiplicative Mahler measure** is the real number

$$
M(P)=\begin{cases}
\displaystyle\exp\left(\frac1{2\pi}\int_0^{2\pi}\log|P(e^{i\theta})|\,d\theta\right),&P\ne0,\\
0,&P=0.
\end{cases}
$$

The integral is a Lebesgue integral, with $i^2=-1$ and $\log 0=0$ at zeros on the circle. The zero polynomial uses the separate second clause, not the exponential of its logarithmic mean.

## Sources

- Mathlib: [Polynomial.mahlerMeasure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L81 "Polynomial.mahlerMeasure").
- Mathlib: [Polynomial.mahlerMeasure_def_of_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L84 "Polynomial.mahlerMeasure_def_of_ne_zero") for the displayed integral and [Polynomial.mahlerMeasure_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L94 "Polynomial.mahlerMeasure_zero") for the zero case.
