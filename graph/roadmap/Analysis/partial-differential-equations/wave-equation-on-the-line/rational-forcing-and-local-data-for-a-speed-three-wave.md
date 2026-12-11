# A speed-three wave with rational forcing and local Cauchy data

Consider a string on the whole real line with initial displacement $x^2$ and initial velocity $9x$. At every real time $t$ let its displacement satisfy

$$u_{tt}-9u_{xx}=\frac{18}{1+t^2}.$$

The classical solution, for positive and negative time alike, is

$$u(x,t)=x^2+9xt+9t^2+18t\arctan t-9\log(1+t^2).$$

If the equation and the initial data are only known for $0<x<6$, they still determine this solution in the open diamond $3|t|<x<6-3|t|$. Its sides are the characteristics issuing from the ends of the initial interval. No boundary conditions at $x=0$ or $x=6$ are prescribed.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md): the equation and its two Cauchy traces are imposed pointwise on a twice continuously differentiable displacement.
- [Real logarithm](../../special-functions/elementary-transcendental-functions/real-logarithm/log.md): the logarithm has positive argument $1+t^2$; $\arctan$ denotes the inverse of tangent with values in $(-\pi/2,\pi/2)$.

## Proof depends on

- [Duhamel's formula for the forced wave equation on the line](duhamel-s-formula-for-the-forced-wave-equation-on-the-line.md): apply the whole-line formula at speed three (rescale the spatial coordinate in the unit-speed version); the time integral has weight $t-\tau$ after integrating over the characteristic interval.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): evaluate the smooth antiderivatives on the interval between zero and the observation time.
- [Finite speed of propagation and domain of dependence for the wave equation](../riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md): fix an observation point and put $T=|t|$. The base of its characteristic triangle is $[x-3T,x+3T]$. In the displayed diamond this closed interval, and hence the entire triangle, stays inside the known strip. Subtract two solutions there, reversing time first when $t<0$. Their difference has zero Cauchy data on the base and solves the homogeneous equation on the triangle. The shrinking-interval energy argument is local: integration by parts uses only that triangle, gives nonpositive outgoing flux in the energy derivative, and keeps its initially zero energy zero. Thus the difference vanishes at the vertex by continuity. No whole-line homogeneous extension or lateral boundary data are required.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=76), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.5.4, worked Example 2.5.2(a)–(b), (2.5.15)–(2.5.16) and its characteristic diagram, p. 66; see the forced-wave formula (2.5.14) on p. 65 and [Proposition 2.5.2, p. 63](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=73), which localizes the forcing to the triangle and the data to its base.
- For the elementary antiderivatives only: Mathlib, [`Real.hasDerivAt_arctan`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/ArctanDeriv.lean#L82-L83) and [`Real.hasDerivAt_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L53-L54).
