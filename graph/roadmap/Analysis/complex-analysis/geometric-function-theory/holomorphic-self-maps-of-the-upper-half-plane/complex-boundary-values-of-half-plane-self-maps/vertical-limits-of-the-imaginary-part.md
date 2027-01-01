# Vertical limits of the imaginary part of a Herglotz function

Let $F$ be a holomorphic self-map of the upper half-plane. Write $\mu$ for its positive Borel representing measure on $\mathbb R$, in the convention

$$
F(z)=a+bz+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t)
\qquad (\operatorname{Im}z>0),
$$

where $a\in\mathbb R$, $b\ge0$ and $\int_{\mathbb R}(1+t^2)^{-1}\,d\mu(t)<\infty$.

Write $m$ for Lebesgue measure on $\mathbb R$ and $\mu_{\rm sc}$ for the singular continuous part of $\mu$ relative to $m$: the restriction of its singular part to the complement of $\{x:\mu(\{x\})>0\}$.

The vertical limit

$$
\lim_{y\downarrow0}\operatorname{Im}F(x+iy)
$$

exists as a finite nonnegative number for $m$-almost every $x$. For $\mu$-almost every $x$ it exists in $[0,+\infty]$. The set where the limit is $+\infty$ carries $\mu_{\rm sc}$, meaning that its complement has $\mu_{\rm sc}$-measure zero.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](../imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [The measure restricted to a subset](../../../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Symmetric density bounds for the imaginary part of a Herglotz function](symmetric-density-bounds-for-the-imaginary-part.md)
- [Locally finite measures on σ-compact pseudometrizable spaces are regular](../../../../../MeasureTheory/measures/regular-measures/outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md): regularity of the representing measure on the line.
- [Finite small-ball derivative almost everywhere](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/finite-small-ball-derivative-almost-everywhere.md): the finite density of $\mu$ relative to $m$ at $m$-almost every point.
- [Decomposition on the finite lower ball-density locus](../../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/decomposition-on-the-finite-lower-ball-density-locus.md): the singular part is carried by the infinite lower-density set. Both small-ball results use closed intervals in dimension one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.27, (3.110)–(3.111) and the singular continuous support assertion, p. 126; the finite Lebesgue-almost-everywhere limit is used in the proof of Corollary 3.29, p. 127. See [Theorem 3.20, (3.94)–(3.96), p. 121](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133) for the representation, [§3.2, (3.74)–(3.75), pp. 114–115](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=126) for the measure components, and [§A.10, Theorems A.45–A.46, pp. 337–338](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=349) for the density and support statements.
