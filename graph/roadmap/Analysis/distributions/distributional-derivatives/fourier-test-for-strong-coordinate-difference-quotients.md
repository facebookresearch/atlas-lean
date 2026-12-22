# Fourier test for strong convergence of coordinate difference quotients

Fix $1\le j\le d$ and $f\in L^2(\mathbb R^d;\mathbb C)$. Write $\widehat f$ for the unitary Fourier transform in cycles per unit length (forward phase $e^{-2\pi i x\cdot\xi}$). For real $h\ne0$, let

$$D_j^h f(x)=\frac{f(x+h e_j)-f(x)}{h}.$$

As $h\to0$ through either sign, these quotients converge in $L^2$ if and only if $\xi_j\widehat f(\xi)\in L^2$. For $f\in H^1(\mathbb R^d)$ the limit is the weak partial derivative $\partial_j f$, whose transform is $2\pi i\xi_j\widehat f$.

## Depends on

- [Weak derivative of order `m` on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): for the first derivative, the test identity has a minus sign; for complex functions it can equivalently be checked on the real and imaginary parts.
- [Translation, modulation, and time-frequency shift operators](../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): the shift $f(x+h e_j)$ is $T_{-h e_j}f$, so the numerator is well-defined as a difference of square-integrable classes.
- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md): take $s=1$; switching between angular frequency and cycles rescales $\xi$ and gives the same space.
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): it defines the unitary $L^2$ transform $\widehat f$ in cycles used in the statement.

## Proof depends on

- [Heisenberg commutation relations and Fourier intertwining](../../harmonic-analysis/time-frequency-representations/heisenberg-commutation-relations.md): Fourier translation intertwining gives $\widehat{D_j^h f}=m_h\widehat f$ with $m_h(\xi)=(e^{2\pi i h\xi_j}-1)/h$. This converges pointwise as a multiplier to $m(\xi)=2\pi i\xi_j$. The integral of the derivative of $e^{is}$ along a real interval gives $|e^{is}-1|\le |s|$, hence $|m_h|\le2\pi|\xi_j|$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): if $\xi_j\widehat f\in L^2$, the squared error $|(m_h-m)\widehat f|^2$ tends to zero and is bounded by $16\pi^2|\xi_j\widehat f|^2$. Conversely, if the quotients converge to $g$ in $L^2$, the transformed quotients converge to $\widehat g$ there. On each strip $|\xi_j|\le M$ the same squared-error argument, now with dominator $16\pi^2M^2|\widehat f|^2$, gives the local $L^2$ limit $m\widehat f$. Uniqueness of the norm limit on each strip and their countable exhaustion show $m\widehat f=\widehat g$ almost everywhere, so the required product is square integrable.
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): the unitary transform transfers the norm limits in both directions. To identify the weak derivative, test against a smooth compactly supported $\phi$. Translating the first term gives $\int D_j^h f\,\phi=-\int f D_j^{-h}\phi$. The test quotients converge in $L^2$ to $\partial_j\phi$: they converge pointwise, remain bounded by $\|\partial_j\phi\|_\infty$, and for $|h|\le1$ vanish outside a single compact set. Passing to both pairing limits by Cauchy–Schwarz yields $\int g\phi=-\int f\partial_j\phi$. For $H^1$ data the Fourier weight defining $H^1$ implies $\xi_j\widehat f\in L^2$, and the weak derivative is unique up to null sets.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=209), AMS Graduate Studies in Mathematics 157 (2014), §7.2, Problem 7.9, printed p. 197. This strong-limit criterion and the identification for first-order Sobolev functions are posed as an exercise in Problem 7.9. The Fourier definition of the Sobolev class and its derivative are (7.19), (7.21)–(7.23), pp. 194–195. Here angular frequency is replaced by $2\pi\xi$ throughout.
