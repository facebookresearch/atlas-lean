# Contextual equivalence and inhabitation in atomic System F

Can two programs be distinguished by a context that returns a Boolean? What if the context returns a Church numeral instead? Pistone and Tranchini state that **both** contextual equivalence problems are undecidable in atomic System F (Theorem 23). Their result concerns closed terms at an arbitrary common type, not just terms that represent numerical functions.

## The calculus and its observations

- [Typing in atomic System F](atomic-typing.md)
- [Boolean and numeral observations in atomic System F](observations.md)
- [Atomic typing implies simple typing after type erasure](simple-type-erasure.md)

The paper distinguishes deciding whether a term has a type from deciding what all contexts can observe about it. Theorem 8 decides type checking for Curry-style atomic System F; Corollary 9 decides whether a term has *some* type in a given context. For closed terms of numerical function type, Proposition 19 gives a decision procedure for numeral observations in atomic System F, and states undecidability in ML and in $\mathrm F_1$ (where quantifiers may be instantiated at quantifier-free types). In full System F a test for equality of numerals connects the two observation types. The authors note after Definition 11 that this test is not typable in the atomic fragment and treat the two observations separately.

## From first-order sequents to type inhabitation

- [Restricted sequents of dyadic intuitionistic logic](dyadic-sequents.md)
- [Undecidability of restricted dyadic sequent provability](dyadic-undecidability.md)
- [Encoding a binary predicate as a System F type](dyadic-atom-encoding.md)
- [Guard types for translating a first-order quantifier](quantifier-guards.md)
- [Reflection of translated dyadic sequents in System F](dyadic-reflection.md)

The two directions in §3 differ. Proposition 1 asserts that a derivable first-order sequent gives an atomic typing derivation of its translated conclusion, with additional guard assumptions for variables free in the conclusion but not in the premises. Theorem 2 reflects a derivation of the translation of $\bot$ in full System F back to one of the restricted sequents. The authors conclude that inhabitation is undecidable in atomic System F and in $\mathrm F_1$ (Corollary 3). They distinguish this route from undecidability of atomic second-order logic with disjunction: the polymorphic encoding of disjunction is not faithful in the atomic calculus (Remark 5). For comparison, see [inhabitation in full System F](../../curry-style-system-f/inhabitation-in-system-f-is-undecidable.md).

## The Boolean test

- [The argument type associated with pointed inhabitation](pointed-argument.md)
- [An inhabitant gives a term in the left summand](inhabitant-transfer.md)

Section 6 uses inhabitation in the extension with one distinguished element, not just inhabitation in the original calculus. Given a type $A$ of the extension, the comparison takes place in the original calculus at type $(A^*\mathbin{\widetilde{+}}I)\to\mathsf{Bool}$, where $I=\forall X.\,X\to X$ and $\widetilde{+}$ is the polymorphically encoded sum. One test always returns false; the other is intended to return true on the left injection and false on the right. An inhabitant of $A$ supplies a left argument. For the opposite direction the authors analyze normal observation contexts (Lemmas 20–21).

Proposition 22 states the polarity explicitly: the two tests are **distinguishable** by a Boolean observation if and only if $A$ is inhabited in the extension. Theorem 23 states undecidability for both Boolean and numeral observations; §6 refers the numeral-context argument to Appendix C of the full version.

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), *FSCD 2021*, LIPIcs 195, article 27. See §2 for the calculi and encoded sums; §3, Proposition 1, Theorem 2, Corollary 3 and Remark 5 for inhabitation; §4, Lemma 7, Theorem 8 and Corollary 9 for typing; §5, Definition 11 and Proposition 19 for observations; and §6, Lemmas 20–21, Proposition 22 and Theorem 23 for the general problem.
- [Full version, arXiv:2105.00748v1](https://arxiv.org/abs/2105.00748v1), Appendix C (numeral observations). Numbered references above are to the published FSCD version.
