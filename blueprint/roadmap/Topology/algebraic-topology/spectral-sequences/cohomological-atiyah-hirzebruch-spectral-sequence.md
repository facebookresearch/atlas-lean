# The additive cohomological Atiyah–Hirzebruch spectral sequence

For any spectrum E and finite CW complex X, the skeletal filtration gives a strongly
convergent cohomological spectral sequence E_2^{s,t}=H^s(X;π_{−t}E)⇒E^{s+t}(X), with d_r
of bidegree (r,1−r). Its filtration is F^sE^n(X)=ker(E^n(X)→E^n(X^{s−1})), using
X^{−1}=∅. No multiplicative structure is asserted.

## Proof sketch

Apply E-cohomology to successive skeletal pairs to form the exact couple. Excision and
suspension identify the first page with cellular cochains with π_{−t}E coefficients, and
the first differential is the cellular differential. Finitely many skeletal degrees make
the filtration exhaustive, complete and finite, so its stable page is the associated
graded of the abutment.

## Depends on

- [CW complexes](../homotopy-theory/cw-complex.md)
- [The reduced cohomology theory of a spectrum](../stable-homotopy-theory/spectrum-cohomology.md)
- [Exact couples](../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)

## Sources

- John Rognes, Introduction to Spectral Sequences II — [checked edition](https://www.mn.uio.no/math/personer/vit/rognes/papers/AH+S.pdf), §4, additive cohomological AHSS; restrict to finite CW X.
