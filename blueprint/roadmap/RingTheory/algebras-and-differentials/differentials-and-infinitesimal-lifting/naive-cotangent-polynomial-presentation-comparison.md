# Polynomial presentations compute the same naive cotangent model

Let $P\twoheadrightarrow B$ be a surjective presentation of a commutative $R$-algebra $B$ by a polynomial $R$-algebra $P$, and let $I$ be its kernel. A lift to the canonical presentation induces a chain-homotopy equivalence $[I/I^2\to B\otimes_P\Omega_{P/R}]\to NL_{B/R}$, with degrees $1$ and $0$. Any two lifts induce chain-homotopic maps. For a commutative square of ring maps $R\to B$ and $R'\to B'$, the induced map in the homotopy category of complexes is independent of the chosen lift between polynomial presentations and is compatible with composition.

## Proof sketch

Choose lifts of the polynomial generators into the target presentation. For two choices, their differences lie in the target kernel; the derivation sending each dx to the class of that difference is the chain homotopy between the two induced conormal complexes. Construct comparison maps in both directions; their composites are homotopic to the identity by the same argument. Composition and scalar transport respect the explicit differential maps.

## Depends on

- [The naive cotangent complex of an ordinary ring map](naive-cotangent-complex.md)
- [The conormal differential exact sequence](conormal-differential-exact-sequence.md)

## Sources

- The Stacks Project, fixed revision a04446e (28 July 2026), Commutative Algebra — [source edition](https://github.com/stacks/stacks-project/blob/a04446e/algebra.tex), lemma-NL-homotopy and complete generator-difference homotopy proof.
