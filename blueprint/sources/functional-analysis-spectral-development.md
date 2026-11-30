# Spectral and unbounded-operator development

This graph slice decomposes the existing unbounded-spectral/trace-class
outline into operator domains and adjoints, projection-valued measures,
spectral integrals, multiplication models, closed forms, polar decomposition
and trace ideals. The existing outline retains its identity and points to
these finer statements.

The bounded self-adjoint multiplication theorem remains a wanted result.
Existing bounded adjoints, scalar spectral measures, Hilbert direct sums and
positive square roots are reused; a bounded square-root theorem is not used
as an unbounded square-root construction.

PR #11958 develops Hilbert spectral-integral and graph-transform APIs, while
PR #8103 supplies related projection and closed-operator applications. Their
pending implementations do not establish the full spectral theorem. The
arbitrary-Hilbert PVM formulation and the separable finite-measure
multiplication formulation retain their distinct hypotheses.

## Broad reading

- Reed and Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*.
- Conway, *A Course in Functional Analysis*.

References remain at book level. The graph records the mathematical
prerequisites; individual implementation tasks can choose detailed proof
routes when expanded.
