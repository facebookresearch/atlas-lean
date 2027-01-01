# Gauge conjugation for bounded measurable transport potentials

Work on $L^2(\mathbb R;\mathbb C)$ with Lebesgue measure. Let $D=-i\,d/dx$ with domain $H^1(\mathbb R;\mathbb C)$, the functions in $L^2$ whose first weak derivative belongs to $L^2$. The free evolution has the sign convention $(e^{-itD}f)(x)=f(x-t)$.

Let $V\in L^\infty(\mathbb R;\mathbb R)$, and let $H=D+M_V$ on the same domain, where $M_V$ denotes multiplication by $V$. Set

$$
F(x)=\int_0^x V(s)\,ds,\qquad (Gf)(x)=e^{-iF(x)}f(x).
$$

The unitary operator $G$ maps $H^1(\mathbb R;\mathbb C)$ onto itself and

$$
H=GDG^*.
$$

For every $t\in\mathbb R$ and $f\in L^2(\mathbb R;\mathbb C)$ the comparison of the two evolutions is given almost everywhere by

$$
(e^{itH}e^{-itD}f)(x)=e^{i(F(x+t)-F(x))}f(x).
$$

## Depends on

- [Sobolev space on Euclidean space](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use $k=1$, $p=2$ on the line for the real and imaginary parts.
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md)
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)

## Proof depends on

- [A whole-space Sobolev representative on coordinate lines](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/one-sobolev-representative-for-all-coordinate-directions.md)
- [Interval Sobolev membership from a locally absolutely continuous representative](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/interval-sobolev-membership-from-a-locally-absolutely-continuous-representative.md)
- [Almost-everywhere derivative of a Banach-valued interval integral](../../../../real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Translation, modulation, and time-frequency shift operators](../../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Stone's theorem on one-parameter unitary groups](stone-theorem-unitary-groups.md)

## Sources

The domain and evolution formulas for bounded real potentials are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=295), AMS Graduate Studies in Mathematics 157 (2014), §8.1, (8.3)–(8.4), pp. 207–208, for the momentum sign in the translation group (not read; unverified).
- S. Richard, *Operator theory on Hilbert spaces*, Nagoya, Spring Semester 2026 (28 June 2026), Example 5.1.3, pp. 64–65, for the free translation group, Definition 5.2.1, (5.7), p. 68, for the order of the evolution operators, and Example 5.2.8, p. 72, for the gauge in the integrable case (not read; unverified).
