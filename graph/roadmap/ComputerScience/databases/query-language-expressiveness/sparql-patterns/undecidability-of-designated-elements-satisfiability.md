# Satisfiability with two designated elements is undecidable

Fix distinct IRIs $a,b$. It is undecidable whether a Downward Algebra expression $e$ has a finite witness $J$ with $e(J)\ne\varnothing$ and $a,b$ both in the active domain of $J$.

## Proof sketch

The source identifies $ab$-satisfiability with two-satisfiability: Downward Algebra expressions do not distinguish isomorphic binary relations, so the two designated names do not change the existence of such a witness.

## Depends on

- [Downward Algebra satisfiability with two designated elements](designated-elements-satisfiability-in-the-downward-algebra.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-satisfiability in the Downward Algebra is undecidable](undecidability-of-two-satisfiability.md)
- [Isomorphism invariance of Downward Algebra nonemptiness](isomorphism-invariance-of-downward-algebra-nonemptiness.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.4, p. 417.
