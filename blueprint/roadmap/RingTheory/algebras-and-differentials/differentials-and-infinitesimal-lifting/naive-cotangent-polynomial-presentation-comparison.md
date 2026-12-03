# Polynomial presentations compute the same naive cotangent model

If P→B is any polynomial R-algebra presentation with kernel I, $[I/I²→Ω_{P/R}⊗_P B]$ is canonically equivalent up to chain homotopy to $NL_{B/R}$. Maps of presentations induce the same derived map, independently of the chosen polynomial lifts.

## Proof sketch

Choose lifts of the polynomial generators into the target presentation. For two choices, their differences lie in the target kernel; the derivation sending each dx to the class of that difference is the chain homotopy between the two induced conormal complexes. Construct comparison maps in both directions; their composites are homotopic to the identity by the same argument. Composition and scalar transport respect the explicit differential maps.

## Depends on

- [The naive cotangent complex of an ordinary ring map](naive-cotangent-complex.md)
- [The conormal differential exact sequence](conormal-differential-exact-sequence.md)

## Sources

- The Stacks Project, fixed revision a04446e (28 July 2026), Commutative Algebra — [source edition](https://github.com/stacks/stacks-project/blob/a04446e/algebra.tex), lemma-NL-homotopy and complete generator-difference homotopy proof.
