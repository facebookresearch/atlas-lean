# Polynomial-time pure equilibria in symmetric network congestion games

There is one polynomial-time algorithm, under the existing bitstring encodings,
which on every well-formed feasible input computes a minimum-cost integral flow
of value `k` in the graph with `k` parallel unit-capacity copies of each arc, of
costs `dₑ(1), …, dₑ(k)`, and its decomposition into `k` simple player paths.
The copies used on each arc form an initial segment, their cost equals the
profile's Rosenthal potential, and the profile globally minimizes that potential
and is a pure Nash equilibrium. The last implication is Rosenthal's exact-potential
theorem `CongestionGame.isExactPotential_potential`.

This is the finite-input version: nonnegative rational delay tables are supplied
explicitly, and the player count is unary so that constructing and returning `k`
paths has polynomial output size. Rational costs reduce to the source's integer
cost model by positive scaling. Nonnegativity permits removal of circulations
without increasing flow cost; the algorithm selects a minimum flow consisting
entirely of the returned paths, including when zero-cost circulations exist.
Feasibility means that a common source-to-sink path exists. The source states its delays as
integers with no sign condition (Section 2); its min-cost-flow step needs nonnegative costs.

## Sources

- A. Fabrikant, C. Papadimitriou and K. Talwar, "The Complexity of Pure Nash Equilibria", Proceedings of STOC (2004), Theorem 2.
