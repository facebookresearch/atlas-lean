# Classical functional-analysis development

This source record connects the graph's duality, tensor, interpolation and
semigroup expansions to the reusable functional-analysis API program.

The eight expansion nodes describe mathematical families to decompose. Their
`not_ready` markers keep them in Atlas's graph-task list rather than treating
them as ready formalization tasks. The Hadamard prerequisite reuses the
existing pinned Mathlib result.

## Implementation context

Existing Atlas APIs provide normed and inner-product spaces, continuous linear
maps, separation and duality, signed and complex measure integration, Riesz
representation, and completed Hilbert tensor constructions. The operator and
measure contribution in PR #7652 and the analytic projection and normed-function
contribution in PR #8103 support this development. Their pending state does
not supply proof credit for these planned families.

## Broad reading

- Conway, *A Course in Functional Analysis*.
- Trèves, *Topological Vector Spaces, Distributions and Kernels*.
- Schaefer and Wolff, *Topological Vector Spaces*.
- Ryan, *Introduction to Tensor Products of Banach Spaces*.
- Bergh and Löfström, *Interpolation Spaces: An Introduction*.
- Bennett and Sharpley, *Interpolation of Operators*.
- Engel and Nagel, *One-Parameter Semigroups for Linear Evolution Equations*.
- Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*.
- Kato, *Perturbation Theory for Linear Operators*.

The source references remain at book level. Detailed proof-route locators can
be chosen when each graph task is expanded.
