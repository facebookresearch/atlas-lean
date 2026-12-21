# Equilibria of SPLC markets can be chosen rational

Let $M$ be a Fisher market or an Arrow–Debreu market with [additively separable piecewise-linear concave utilities](splc-fisher-and-arrow-debreu-markets.md), all of whose parameters are rational.

**Theorem.** If $M$ has equilibrium prices, then it has equilibrium prices whose entries are rational numbers that can be written with a number of bits bounded by a polynomial in the size of $M$.

## Depends on

- [Fisher and Arrow–Debreu markets with separable piecewise-linear concave utilities](splc-fisher-and-arrow-debreu-markets.md)

## Proof depends on

- [A linear program attaining its minimum attains it at a basic point](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/exists-basic-optimal.md)
- [Basic feasible points are the extreme points](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)
- [Vertices of standard-form polyhedra have small denominators](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/vertices-of-standard-form-polyhedra-have-small-denominators.md)
- [The measure L exceeds the encoding size by at most a constant](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/the-measure-l-is-at-most-the-encoding-size.md)
- [Max-flow min-cut theorem](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/max-flow-min-cut.md)

## Proof sketch

For a Fisher market the source fixes which segments an equilibrium allocates fully and which partially, and writes the equilibrium conditions as a linear program in the prices and the flows of a network: prices are equilibrium prices exactly when the maximum flow of that network equals the total unspent money (Lemma 3.1). The given equilibrium is an optimal solution of this program. After clearing denominators and writing the program in standard form, a [basic optimal solution](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/exists-basic-optimal.md) exists; it is a vertex of the feasible polyhedron by [the characterization of basic points](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md), so its entries are fractions with numerators and denominator below $2^L$ by [the vertex denominator bound](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/vertices-of-standard-form-polyhedra-have-small-denominators.md), and $L$ is at most the encoding size plus $3$ by [the bound on $L$](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/the-measure-l-is-at-most-the-encoding-size.md). For an Arrow–Debreu market the budgets $p \cdot w(i)$ are linear in the prices and the scale of an equilibrium is free, so the same argument applies with the total value of the goods fixed to one. Lemma 3.1 rests on the max-flow min-cut theorem linked above.

## Sources

- V. V. Vazirani and M. Yannakakis, "Market equilibrium under separable, piecewise-linear, concave utilities", *Journal of the ACM* 58(3), Article 10, 2011, <https://doi.org/10.1145/1970392.1970394>: Section 2 (the Fisher model), Sections 3–5 (Lemma 3.1, Theorems 4.1 and 5.1), Section 6 (the Arrow–Debreu model) and Section 8 (Theorem 8.1, Lemmas 8.2 and 8.3).
