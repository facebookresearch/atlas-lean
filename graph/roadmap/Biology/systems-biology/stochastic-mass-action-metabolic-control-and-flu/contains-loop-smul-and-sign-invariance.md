# Loops of an internal flux scale and depend only on its sign vector

For the internal
stoichiometric matrix `A` and an internal flux `v`, every positive multiple `c • x` of a loop
`x` of `v` (a nonzero kernel vector `A *ᵥ x = 0` with `Real.sign (x i)` equal to
`Real.sign (v i)` or `0` for every `i`) is again a loop of `v`, and whether `v` contains a loop
depends only on its sign vector: if `Real.sign (v i) = Real.sign (w i)` for every `i`, then
`ContainsLoop A v ↔ ContainsLoop A w`.

## Sources

- D. De Martino, F. Capuani, M. Mori, A. De Martino and E. Marinari, "Counting and correcting thermodynamically infeasible flux cycles in genome-scale metabolic networks", Metabolites 3 (2013), 946–966, Section 1, Equation (3), and Section 2.2.4, Figure 2 and Equations (8)–(11), doi:10.3390/metabo3040946. The source gives the loop criterion on active internal reactions; it does not state the positive-scaling and equal-sign-vector conclusions for arbitrary finite real matrices and flux vectors in this form.
