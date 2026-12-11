# Full vertical boundary values for a Herglotz function

Let $F:\mathbb C_+\to\mathbb C_+$ be holomorphic with associated positive Borel measure $\mu$ in the representation

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac1{t-z}-\frac{t}{1+t^2}\right)d\mu(t),\qquad a\in\mathbb R,\quad b\ge0,\quad \int_{\mathbb R}\frac{d\mu(t)}{1+t^2}<\infty.$$

Then the vertical limit $\lim_{y\downarrow0}F(x+iy)$ exists in $\mathbb C\cup\{\infty\}$ for Lebesgue-almost every $x$ and for $\mu$-almost every $x$. It is a finite complex number for Lebesgue-almost every $x$. The assertion for the representing measure allows the value $\infty$, meaning that the modulus tends to infinity.

## Depends on

- [Upper Half Plane](../../../../../AlgebraicGeometry/hodge-theory/limiting-hodge-structures/upper-half-plane.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Two half-plane maps from the principal square root](two-half-plane-maps-from-the-principal-square-root.md): apply the finite imaginary-part limits to $G$ and $iG$ on a common set of full Lebesgue measure. They give both components of the limit of $G$ there. Squaring gives the finite limit of $F$, without assuming a principal-value integral for its real part.
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md): the absolutely continuous part inherits the full Lebesgue-measure set. On a carrier of the singular continuous part use $\operatorname{Im}F\to+\infty$. At an atom of mass $m>0$, $y\operatorname{Im}F(x+iy)\to m$ gives the same divergence, which implies $|F|\to\infty$.

## Expansion

Attach Theorem 3.27 on the vertical imaginary part: its Lebesgue-almost-everywhere finiteness for each auxiliary map and its infinite boundary value on a carrier of the singular continuous part of the original measure; for point masses use Lemma 3.25, p. 125.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, representation (3.94), Corollary 3.29, (3.112) and proof, pp. 126–127; Theorem 3.27, (3.110)–(3.111), p. 126, and the atom limit of Lemma 3.25, (3.108), p. 125.
