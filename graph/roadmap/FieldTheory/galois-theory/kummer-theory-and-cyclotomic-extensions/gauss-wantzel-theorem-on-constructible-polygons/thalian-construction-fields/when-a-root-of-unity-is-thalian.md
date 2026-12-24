# When a root of unity is Thalian

For an integer $m>2$, let $\zeta_m=\exp(2\pi i/m)$. Mark $0,1,\zeta_m$ in the complex plane. Write $\Pi[\zeta_m]$ for the set of points constructible from these marks using only joins of two distinct marked points, unique intersections of constructed lines, and perpendicular bisectors of segments joining distinct marked points.

Alperin's root-of-unity criterion is

$$
i\in\Pi[\zeta_m]\quad\Longleftrightarrow\quad 4\mid m.
$$

The root $\zeta_m$ is supplied at the start; $i$ is the point whose constructibility is in question.

## Depends on

- [Standard primitive n-th root of unity $e^{2\pi i/n}$](../../../../../LinearAlgebra/special-matrices/circulant-matrices/the-fourier-matrix/zeta.md), for the distinguished root $\zeta_m$.
- [A field criterion for constructing the imaginary unit](field-criterion-for-the-imaginary-unit.md), for the starting data, allowed operations and meaning of Thalian.
- [The bisector through a segment midpoint](../../../../../Geometry/euclidean-geometry/distances-and-projections/perpendicular-bisectors/the-bisector-through-a-segment-midpoint.md), for the perpendicular bisectors among the allowed operations.

## Proof depends on

- Alperin's field criterion (Theorem 2.11, p. 125) applied to the real and imaginary parts of $\zeta_m$.
- [Minimal polynomial of $2\cos(2\pi k/n)$ for $k$ coprime to $n$](../../../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/real-cyclotomic-polynomials-and-2cos-2-k-n/real-cyclotomic-polynomial-eq-minpoly-tw.md) and [Real cyclotomic polynomial has degree half the totient](../../../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/real-cyclotomic-polynomials-and-2cos-2-k-n/nat-degree-real-cyclotomic-polynomial.md), for the cosine-field degree in the proof. Alperin credits D. H. Lehmer for the degree of $\sin(2\pi/m)$ when $4\nmid m$.

## Expansion

Formalize Corollary 2.14 for the specified root and starting set, keeping $m>2$ explicit.

## Sources

- Roger C. Alperin, [*A Mathematical Theory of Origami Constructions and Numbers*](https://nyjm.albany.edu/j/2000/6-8.pdf), *New York Journal of Mathematics* **6** (2000), 119–133. Printed journal pages: §2.1, p. 121; notation on p. 123; Theorem 2.11 and Corollary 2.14 with its proof and citation to Lehmer, p. 125.
