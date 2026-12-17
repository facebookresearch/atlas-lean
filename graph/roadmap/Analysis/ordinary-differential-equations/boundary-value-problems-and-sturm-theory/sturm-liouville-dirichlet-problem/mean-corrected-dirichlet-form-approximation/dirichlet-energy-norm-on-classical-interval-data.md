# Dirichlet energy norm on classical interval data

On complex $L^2(0,\pi)$ with Lebesgue measure let $Af=-f''$ on $D_0=\{f\in C^2[0,\pi]: f(0)=f(\pi)=0\}$. Its shifted form inner product, conjugate-linear in the first argument, is

$$\langle g,f\rangle_A=\langle g,(A+I)f\rangle=\int_0^\pi (\overline{g'}f'+\overline g f)\,dx.$$

The induced norm is the energy norm used to complete $D_0$. No endpoint value of $f'$ is prescribed.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate the derivative of the product of the conjugated test and the first derivative of the other function, using real and imaginary parts; the boundary contribution is zero by the endpoint values.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=90), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, shifted inner product (2.47), p. 77, and Example (2.52)–(2.55), p. 78. The interval computation is worked in (2.53)–(2.55). The general absolutely continuous integration-by-parts identity (2.119) is stated on p. 95; its proof is posed as an exercise in Problem 2.30, p. 96.
