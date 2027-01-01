# When the translates of one function span a dense subspace of $L^2$

Let $n\ge1$ and let $f\in L^2(\mathbb R^n;\mathbb C)$ with Lebesgue measure. Write $T_af(x)=f(x-a)$ and let $\widehat f$ be its unitary Fourier transform in the cycles-per-unit convention (kernel $e^{-2\pi i x\cdot\xi}$ on integrable functions). Then

$$\overline{\operatorname{span}_{\mathbb C}\{T_af:a\in\mathbb R^n\}}^{\,L^2}=L^2(\mathbb R^n;\mathbb C)
\quad\Longleftrightarrow\quad \widehat f(\xi)\ne0\text{ for almost every }\xi.$$

The span uses finite linear combinations and the closure is in norm. The criterion is a statement about an $L^2$ class, not a pointwise nonvanishing requirement.

## Depends on

- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md): use spatial translations only, with all real translation parameters.
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md): defines the unitary $L^2$ Fourier transform $\widehat f$ used in the criterion.

## Proof depends on

- [Existence and uniqueness of the nearest point](../../hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md): let $K$ be the closed complex span of the translates. If $w\notin K$, choose its nearest point $p\in K$ in the underlying real Hilbert space. The residual $r=w-p$ is nonzero. For $v\in K$, $\|r-av\|^2$ is minimized at $a=0$ over real $a$, so $\operatorname{Re}\langle r,v\rangle=0$. Applying the same test to $iv\in K$ gives $\operatorname{Im}\langle r,v\rangle=0$. Thus any proper closed span has a nonzero orthogonal vector; conversely, such a vector precludes density.
- [Heisenberg commutation relations and Fourier intertwining](heisenberg-commutation-relations.md): use $\widehat{T_a f}(\xi)=e^{-2\pi i a\cdot\xi}\widehat f(\xi)$ in the cycles-per-unit convention.
- [Plancherel inner-product identity on $L^2$](plancherel-inner-product-identity.md): a vector $g$ is orthogonal to every translate if and only if the Fourier integral of $h=\overline{\widehat g}\,\widehat f$ is zero for every $a$; $h\in L^1$ by Cauchy–Schwarz. Injectivity of this integral gives $h=0$ almost everywhere, so $g=0$ if $\widehat f$ is nonzero almost everywhere. Conversely, if its zero set has positive measure, intersect it with a sufficiently large ball to get a set of finite positive measure. The inverse transform of that set’s indicator is nonzero and perpendicular to every translate.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): for the injectivity step, pair the zero Fourier integral of $h$ against a Schwartz test. Fubini gives zero pairing of $h$ with the transform of that test.
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md): the inverse transform preserves Schwartz functions as well, by reflection.
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md): Schwartz inversion therefore gives zero pairing with every smooth compactly supported test. It also puts every such test in the range of the Plancherel isometry. That range is closed by completeness and contains a dense subset of $L^2$, so the inverse transform used for the indicator witness exists.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): approximate the conjugate phase of $h$ in $L^1(|h|\,d\xi)$ by such tests to get $\int |h|=0$.

## Related topics

- [$L^2$ Fourier transforms as limits of integrals over balls](l2-fourier-transforms-as-limits-of-integrals-over-balls.md): the linked forward transform $\mathcal F_2$ uses angular frequency; in this page’s convention $\widehat f(\xi)=(2\pi)^{n/2}(\mathcal F_2 f)(2\pi\xi)$ almost everywhere. This dilation preserves null sets.

- [Wiener's Tauberian theorem on $L^1(\mathbb{R})$](../../sequences-and-series/summability/wiener-tauberian-l1.md): the $L^1$ theorem on the line assumes pointwise nonvanishing and approximates in integral norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=206), AMS Graduate Studies in Mathematics 157 (2014), §7.1, Problem 7.7 (Wiener), p. 194. The equivalence is posed as an exercise in Problem 7.7; its hint points to Lemma 7.2, (7.5), p. 188, and the orthogonal-complement criterion. Theorem 7.5, p. 190, gives the unitary transform; Lemma 7.7, p. 191, proves injectivity on integrable functions. The argument above verifies the equivalence.
