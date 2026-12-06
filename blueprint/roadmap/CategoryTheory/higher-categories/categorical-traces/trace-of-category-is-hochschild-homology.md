# Categorical trace is Hochschild homology

In Cat^Mor(E), the trace of the endomorphism represented by an A-bimodule M is
canonically HH_E(A,M), natural in the category and bimodule. The trace of the identity
is HH_E(A) with its coherent circle action. For E the finite spectra, this specializes
to the topological Hochschild homology interpretation.

## Proof sketch

The evaluation map of the duality Ind(A^op)⊗_E Ind(A)→Ind(E) is the Hochschild bar
realization. The source verifies the triangle comparison by an extra degeneracy
inserting the distinguished object, so its evaluation on M is the trace; the identity
bimodule then receives the circle refinement.

## Depends on

- [Hochschild homology of a stable linear category with coefficients](hochschild-homology-with-coefficients.md)
- [Functorial symmetric monoidal higher trace](functorial-higher-trace.md)
- [Rigid-linear Morita infinity-two-category](rigid-linear-morita-infinity-two-category.md)

## Proof depends on

- [Circle-invariant refinement of higher trace](circle-equivariant-higher-trace.md)

## Sources

- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, Higher traces, noncommutative motives, and the categorified Chern character, Advances in Mathematics (2017), DOI 10.1016/j.aim.2017.01.008 — [checked edition](https://arxiv.org/pdf/1511.03589v3), Proposition 4.24, complete proof; §4.5 and Remark 4.4.
