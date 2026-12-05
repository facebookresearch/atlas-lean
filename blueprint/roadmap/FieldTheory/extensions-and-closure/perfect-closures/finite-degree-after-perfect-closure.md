# Finite degrees after passing to a perfect closure

Let k have prime characteristic p, let k^perf be its perfect closure inside an algebraic closure, and let N/k be finite in that algebraic closure. Then [N:k]=p^s[N k^perf:k^perf] for some s≥0.

## Proof sketch

The separable elements form N_sep, and N/N_sep is purely inseparable: an appropriate p-power of each element has separable minimal polynomial. A finite purely inseparable extension has p-power degree. Separable irreducible polynomials remain irreducible over purely inseparable extensions, so N_sep and k^perf are linearly disjoint over k. Their compositum is perfect and already contains the unique p-power roots defining N; hence N k^perf=N_sep k^perf. Multiply the separable and purely inseparable degrees.

## Depends on

- [Finite field extensions and their degrees](../prime-to-ell-extensions/finite-field-extension.md)
- [Perfect fields](perfect-field.md)
- [The coordinate quotient for a perfect closure](perfect-closure-coordinate-type.md)

## Proof depends on

- [The field structure on the perfect closure](perfect-closure-field-structure.md)
- [Perfectness of the perfect closure](perfect-closure-is-perfect.md)
- [Extension of homomorphisms from a perfect closure](perfect-closure-universal-homomorphism.md)
- [Algebraic extensions of perfect fields are perfect](algebraic-extension-of-perfect-field.md)
- [The relative separable closure](relative-separable-closure.md)
- [Purity over the relative separable closure](purely-inseparable-over-relative-separable-closure.md)
- [Degrees of finite purely inseparable extensions](finite-purely-inseparable-degree.md)
- [Linear disjointness across a purely inseparable base extension](separable-purely-inseparable-linear-disjointness.md)
- [Power characterization of purely inseparable algebras](purely-inseparable-power-characterization.md)
- [Tower law for degrees of field extensions](../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Algebraically closed fields are perfect](algebraically-closed-field-is-perfect.md)
- [Perfect fields have bijective characteristic-power maps](perfect-field-to-bijective-characteristic-power.md)
- [Bijective characteristic powers imply perfectness](bijective-characteristic-power-to-perfect-field.md)

## Sources

- J. S. Milne, Fields and Galois Theory, version 5.10 (September 2022) — [source edition](https://www.jmilne.org/math/CourseNotes/FT.pdf), Remark3.15 separable and purely inseparable degrees, pp38–39; Chapter4 separable/purely-inseparable embedding argument.
- Haesemeyer–Weibel, The Norm Residue Theorem in Motivic Cohomology, Annals of Mathematics Studies 200 (2019) — [source edition](https://press.princeton.edu/books/hardcover/9780691181820/the-norm-residue-theorem-in-motivic-cohomology), Transfer argument1.2, perfect-field reduction.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean), Representative p-power identity from mk_succ_pow87–89 and mk_pow342; perfectness500.
