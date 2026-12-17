# Heat semigroup representation of the Poisson semigroup

Let $A$ be a nonpositive self-adjoint operator on a complex Hilbert space $H$. Write $T(r)=e^{rA}$ for $r\ge0$, and let $B=\sqrt{-A}$ be the nonnegative self-adjoint square root furnished by the spectral calculus. For $t\ge0$, the Poisson semigroup $e^{-tB}$ is given by the following identity on every vector $v\in H$:

$$
e^{-tB}v=\int_0^\infty\frac{e^{-s/2}}{\sqrt{2\pi s}}\,
             T\!\left(\frac{t^2}{2s}\right)v\,ds.
$$

The integral is taken in $H$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Heat evolution for a nonpositive self-adjoint operator](spectral-heat-evolution.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Non-equilibrium steady-state Laplace density of Brownian motion with resetting](../../../../../Probability/stochastic-processes/stochastic-resetting-and-active-particles/brownian-resetting-capstone/brownian-resetting-ness-laplace-density.md): the scalar Gaussian identity is proved here by specializing the linked density. Driver, §47.6.2, (47.10), p. 986 (not read; unverified).
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Scalar coefficient identity of the spectral integral](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

Attach the composition rule for the spectral calculus of a possibly unbounded self-adjoint operator needed for the square-root substitution (for the change of variable in the multiplication-operator model, see Teschl, §3.2, (3.67)–(3.69), p. 113). Driver, §47.6.2, immediately after (47.10), p. 986 (not read; unverified).

- Prove that for every real $x$, $\frac12\int_0^\infty\frac{e^{-s/2-x^2/(2s)}}{\sqrt{2\pi s}}\,ds=\frac12e^{-|x|}$, the case $r=D=\frac12$, $x_0=0$ of [Non-equilibrium steady-state Laplace density of Brownian motion with resetting](../../../../../Probability/stochastic-processes/stochastic-resetting-and-active-particles/brownian-resetting-capstone/brownian-resetting-ness-laplace-density.md).
- Prove that if $A$ is a nonpositive self-adjoint operator and $B=\sqrt{-A}$, then $g(B)=h(A)$ for every bounded Borel function $g$ on $[0,\infty)$, where $h(\lambda)=g(\sqrt{-\lambda})$ for $\lambda\le0$ (used without proof in Driver, 2003, Chapter 47, §47.6.2, p. 986).
- Prove that if $A$ is self-adjoint, $(s,\lambda)\mapsto f(s,\lambda)$ is bounded, measurable in $s$ and Borel in $\lambda$ jointly, and $\varphi\in L^1(0,\infty)$, then $\bigl(\int_0^\infty\varphi(s)f(s,\cdot)\,ds\bigr)(A)v=\int_0^\infty\varphi(s)f(s,A)v\,ds$ for every $v\in H$, the right side a Bochner integral in $H$ (used without proof in Driver, 2003, Chapter 47, §47.6.2, p. 986).

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, UC San Diego lecture notes, June 9, 2003, Chapter 47, §47.6.2, (47.10) and the following display, p. 986. (not read; unverified)
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=114), §3.1, (3.17) and Theorem 3.1, p. 102, and Theorem 3.6, p. 109 (spectral integrals); §3.2, (3.67)–(3.69), p. 113 (change of spectral variable). The scalar specialization and the resulting Poisson semigroup identity on vectors are proved here.
- Read in the June 9, 2003 copy of part 2 of Driver's notes (SHA-256 99bf5426d8f7f1fa7913a062295e01431260f6a4fd9c82e66bb15911ca439d48); the derivation of (47.10) and the spectral substitution are on p. 986.
