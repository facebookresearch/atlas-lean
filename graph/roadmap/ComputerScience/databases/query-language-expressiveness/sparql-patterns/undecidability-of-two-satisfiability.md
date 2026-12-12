# Two-satisfiability in the Downward Algebra is undecidable

There is no algorithm that decides for every Downward Algebra expression $e$ whether $e(J)$ is nonempty for some finite relation $J$ whose active domain has at least two distinct elements.

## Proof sketch

The source separates the two-element-or-larger case from a witness on a single element. Up to isomorphism the only relation with a one-element active domain is $\{(x,x)\}$, on which the expression can be evaluated separately. A decision procedure for two-satisfiability would therefore decide ordinary satisfiability.

## Depends on

- [Two-satisfiability in the Downward Algebra](two-satisfiability-in-the-downward-algebra.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite satisfiability in the Downward Algebra is undecidable](undecidability-of-downward-algebra-satisfiability.md)
- [Isomorphism invariance of Downward Algebra nonemptiness](isomorphism-invariance-of-downward-algebra-nonemptiness.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.3, p. 416.
