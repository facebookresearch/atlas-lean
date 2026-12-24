# Orthogonal symmetry and parity from the Fourier integral

Let $d\ge1$, let $f\in L^1(\mathbb R^d;\mathbb C)$ for Lebesgue measure, and write $F(\xi)=\int f(x)e^{-ix\cdot\xi}\,dx$. The following two conditions are equivalent:

- For every orthogonal matrix $Q$, $f(Qx)=f(x)$ for almost every $x$.
- $F$ is radial: it has the same value at every pair of frequencies of equal Euclidean length.

If $f$ is real almost everywhere, then $F$ is real at every frequency exactly when $f$ is even almost everywhere, and $F$ is purely imaginary at every frequency exactly when $f$ is odd almost everywhere. Here even and odd refer to simultaneous reversal of all coordinates, not separate reversal of each coordinate.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), here $L^1$ for Lebesgue measure on $\mathbb R^d$.
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md), for the Euclidean length of frequencies.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), for Lebesgue measure on $\mathbb R^d$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), for the integral defining $F$.
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md): the character in the forward integral has phase $-x\cdot\xi$; integrability makes this a pointwise integral at every frequency.
- [Radial functions on $\mathbb{R}^n$](../../../function-spaces/radial-sobolev-embedding/is-radial.md): for a complex-valued function the equal-on-spheres criterion applies to both its real and imaginary parts. Orthogonal matrices preserve the Euclidean inner product and act transitively on each sphere.

## Proof depends on

- [Fourier transforms under an invertible linear change of variables](fourier-transforms-under-an-invertible-linear-change.md): for an orthogonal $Q$ the determinant has modulus one and $(Q^{-1})^*=Q$. Thus the transform of $f\circ Q$ is $F\circ Q$; changing the common normalization constant does not change this identity. A spatial symmetry implies the frequency symmetry, and the converse follows by injectivity applied separately to $f\circ Q-f$. For real $f$, conjugating the integral gives $F(-\xi)=\overline{F(\xi)}$. It follows that evenness makes $F$ real and oddness makes it purely imaginary. Conversely the respective reality condition makes the transform of $f(-\cdot)-f$ or $f(-\cdot)+f$ vanish.
- [Fourier transform on the Schwartz space](../fourier-transform-clm.md): to see the needed injectivity without assuming $F$ integrable, take $h\in L^1$ whose transform vanishes. For each compactly supported smooth test $\phi$, its transform is Schwartz and therefore integrable. Rescaling the frequency translates the $2\pi$ convention into the angular-frequency convention.
- [Fourier inversion formula](../fourier-inv-fourier-eq.md): invert the test function, not $h$: $\phi(x)=(2\pi)^{-d}\int e^{ix\cdot\xi}\widehat\phi(\xi)\,d\xi$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the double integral against $h(x)$ is absolutely convergent, bounded in absolute integral by $(2\pi)^{-d}\|h\|_1\|\widehat\phi\|_1$. Interchanging the integrals gives $\int h\phi=0$ because $\widehat h(-\xi)=0$.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): in $L^1(|h|\,dx)$ approximate $\overline h/|h|$, set to zero where $h=0$, by compactly supported smooth tests. The pairings then tend to $\int |h|$, which must be zero. This concludes injectivity on equivalence classes, not pointwise injectivity of chosen representatives.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §§5.1–5.2, Problem 7(a,b), printed p. 197, referring in (a) to Problem 1(d), p. 195. Recovering rotational symmetry and testing parity through the real or imaginary character of the transform are posed as exercises. See §5.2.A, Remark 5.2.A.1, (5.2.A.1), p. 189, for the linear-change law.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=203), AMS Graduate Studies in Mathematics 157 (2014), §7.1, Lemma 7.7 and its proof, printed p. 191, for injectivity on integrable functions by testing and Fubini; Lemma 0.41, (0.78), p. 36, for separation by compactly supported smooth tests.
