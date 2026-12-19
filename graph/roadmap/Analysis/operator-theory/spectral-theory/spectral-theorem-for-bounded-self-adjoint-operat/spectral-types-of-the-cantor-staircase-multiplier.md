# Pure point spectral type of the Cantor staircase multiplier

Let $C:[0,1]\to[0,1]$ be the standard middle-thirds Cantor staircase: starting from $[0,1]$, stage $n\ge1$ removes the open middle third of each of the $2^{n-1}$ closed intervals left after stage $n-1$, and $C$ is the continuous nondecreasing function equal to $(2j+1)/2^n$ on the $(j+1)$-th from the left of the open intervals removed at stage $n$ ($0\le j<2^{n-1}$). Let $A$ be multiplication by $C$ on complex $L^2((0,1),dx)$ with **Lebesgue measure**. Then $\sigma(A)=[0,1]$, whereas its eigenvalues are exactly the dyadic rationals strictly between zero and one. Every scalar spectral measure of $A$ is purely atomic. Thus its pure point spectral subspace is the entire Hilbert space; the absolutely continuous and singular continuous spectral subspaces are both zero.

## Depends on

- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md)
- [Eigenvalues of a multiplication operator on $L^2$, measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff-of-measura.md)
- [Spectrum of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=129), AMS Graduate Studies in Mathematics 157 (2014), §3.2, Problem 3.15, printed p. 117, for the operator (multiplication by the Cantor staircase on $L^2(0,1)$), and the example following Lemma A.47, pp. 338–339, for the construction of the staircase. The main result is derived here.
