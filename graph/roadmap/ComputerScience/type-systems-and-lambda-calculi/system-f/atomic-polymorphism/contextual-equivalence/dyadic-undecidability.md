# Undecidability of restricted dyadic sequent provability

No algorithm decides whether a given restricted sequent $\Gamma\vdash\bot$ is derivable in the implication–universal fragment of dyadic intuitionistic first-order logic. The input language is function-free and has finitely many relation symbols of arity at most two. The assumptions are restricted to the three forms in the [sequent definition](dyadic-sequents.md); the succedent is fixed, not an arbitrary input formula.

## Depends on

- [Restricted sequents of dyadic intuitionistic logic](dyadic-sequents.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The lower bound used here is the restricted-sequent problem of Sørensen and Urzyczyn, Theorem 8.8.2, cited in §3 of the source below. It precedes the translation to System F.

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §3, p. 27:6, immediately after conditions (i)–(iii), citing M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Elsevier, 2006, Theorem 8.8.2.
