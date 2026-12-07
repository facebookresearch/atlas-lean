# Polynomially bounded propositional proofs and NP = coNP

Use a fixed finite-alphabet encoding of classical propositional formulas with polynomial-time parsing, formation of negations and translation to and from a standard explicit propositional syntax. For this conventional tautology language, there exists a polynomially bounded Cook–Reckhow propositional proof system if and only if $\mathsf{NP}=\mathsf{coNP}$. Proof and conclusion lengths count symbols. This theorem does not quantify over arbitrary, possibly inefficient, recodings of formulas.

## Proof sketch

A polynomial bound lets a nondeterministic machine guess a short proof word and check its image, so TAUT belongs to NP. Mapping an encoded formula to its negation reduces UNSAT to TAUT; malformed inputs can be sent to a fixed nontautology. Since UNSAT is coNP-complete, every coNP language is then in NP; taking complements gives the reverse inclusion. Conversely, if the classes coincide, TAUT has a polynomial-time predicate with polynomial-length witnesses. Map a well-formed conclusion/witness pair to its conclusion if the predicate accepts, and every other word to a fixed encoded tautology. The map is total, polynomial-time and onto TAUT, and an accepting pair of polynomial length exists for each tautology.

## Depends on

- [Cook–Reckhow propositional proof systems](cookreckhow-propositional-proof-systems.md)
- [Polynomial bounds on proof length in symbols](polynomial-bounds-on-proof-word-length.md)
- [The class NP](../../../TheoryOfComputation/structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/np.md)
- [The class coNP](../../../TheoryOfComputation/structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [coNP-completeness of UNSAT](../../../TheoryOfComputation/structural-complexity/completeness-beyond-np/unsatisfiability/unsat-conp-complete.md)

## Sources

- S. A. Cook and R. A. Reckhow, [“The Relative Efficiency of Propositional Proof Systems”](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf), *Journal of Symbolic Logic* 44 (1979), 36–50, §1, Propositions 1.1 and 1.4, pp. 37–38, and the paragraph combining them on p. 38. The empty-language exception in Proposition 1.4 does not apply to TAUT.
