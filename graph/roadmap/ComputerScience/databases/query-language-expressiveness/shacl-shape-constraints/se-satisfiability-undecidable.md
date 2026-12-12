# Sentence and formula satisfiability in non-recursive SE are undecidable

For the non-recursive fragment of Shape Constraint Logic with **S** (sequence paths) and **E** (property-pair equality), both decision problems are undecidable: whether a sentence has a model and whether a constraint formula holds at some element of some model. The theorem concerns unrestricted satisfiability. Its reduction does not give a fixed bound on the number of binary relation symbols.

**Proof idea.** Starting from the [role-value-map subsumption problem](role-value-map-subsumption-undecidable.md), Pareti, Konstantinidis and Mogavero use the [role-chain encoding](se-role-chain-encoding.md) of the equations and the one disequation. The resulting formula $\psi(x)$ uses no special constructors beyond S and E. For sentences they take a fresh shape predicate $s$ and a constant $c$ and use

$$
s(c)\;\land\;\forall x\,(s(x)\leftrightarrow\psi(x)).
$$

The first conjunct targets the witness; the second defines its shape without recursion.

## Depends on

- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)
- [Non-recursion and satisfiability in Shape Constraint Logic](non-recursive-scl-satisfiability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Subsumption with role-value maps is undecidable](role-value-map-subsumption-undecidable.md)
- [Encoding equality of group words by role-value maps](group-words-as-role-value-maps.md)
- [Encoding role-chain constraints in the SE fragment](se-role-chain-encoding.md)
- [Consistency of a concept and its singleton membership constraint](singleton-concept-constraint.md)

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=42), §7.2, Theorem 16, its preceding paragraph, and its proof (pp. 42–43).
