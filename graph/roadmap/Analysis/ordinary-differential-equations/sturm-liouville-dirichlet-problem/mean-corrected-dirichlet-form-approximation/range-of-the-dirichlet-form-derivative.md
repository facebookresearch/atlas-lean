# Range of the Dirichlet form derivative

Work in complex $L^2(0,\pi)$. For $f\in H^1_0(0,\pi)$ take its absolutely continuous representative on $[0,\pi]$, with square-integrable derivative and both endpoint values zero. The range of $f\mapsto f'$ is precisely

$$\left\{h\in L^2(0,\pi):\int_0^\pi h(t)\,dt=0\right\}=\{1\}^{\perp}.$$

In the reverse direction take the primitive from the left endpoint. Its value at $\pi$ is zero exactly because the integral of $h$ is zero.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the endpoint difference is the integral of the derivative, componentwise in the complex case.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): on the finite interval an $L^2$ derivative belongs to $L^1$ and its primitive is bounded.
- [Weak H10 On](../../../../Physics/elasticity-and-structures/elasticity-boundary-value-problems/the-weak-bar-problem-and-virtual-work-on-a-box/weak-h10-on.md): use the real primitive/mean-zero representation on an interval of length $L=\pi$ for the real and imaginary parts. In the complex Hilbert space the mean-zero condition is $\langle 1,h\rangle=0$.

## Expansion

Attach the absolutely continuous indefinite integral with derivative equal a.e. to its $L^1$ input, in the convention (2.117)–(2.118), p. 95; the endpoint-evaluation identity alone only gives the forward inclusion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=91), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, interval example, identification of the form space at (2.55) on p. 78, and the range identity immediately after (2.58), p. 79; §2.7, (2.117)–(2.120), p. 95 and (2.122), p. 96.
- Pinned Mathlib supplies [absolute continuity of the real indefinite integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L451-L455) and its [almost-everywhere derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean#L65-L69); apply the real assertions to the two components. Neither citation alone identifies the form completion.
