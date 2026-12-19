# Unique decipherability in the monoid of regular languages is undecidable

Fix any finite alphabet $\Sigma$ with $|\Sigma|\ge 2$, numbering its letters from $0$ to $|\Sigma|-1$. Languages over $\Sigma$ form a monoid with product $KL=\{xy:x\in K,\ y\in L\}$ and identity $\{\varepsilon\}$, where $\varepsilon$ is the empty word.

**Theorem (Karhumäki and Saarela).** No algorithm decides, given a finite set $S$ of regular languages over $\Sigma$, whether $S$ freely generates the submonoid it generates. In other words, the question is whether each element of that submonoid has a unique factorization over $S$, with the empty product allowed. The code test compares products of nonempty sequences of members of $S$ for equality as languages, not for nonempty intersection.

The input is a finite list of encoded deterministic finite automata over $\Sigma$, and $S$ is the set of languages they accept. Equal languages count only once, regardless of how they are presented. The list may be empty, in which case the only factorization is the empty one. The alphabet is fixed before the input is given; in particular the theorem includes a fixed binary alphabet.

## Depends on

- [Codes in a semigroup](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-code.md)
- [Encoded deterministic finite automata](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/language.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability for pairs of binary words](undecidability-for-word-pairs.md)
- [Reducing word pairs to regular languages](word-pair-to-language-reduction.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Related topics

- [The language of a word pair](word-pair-language.md)
- [The word-pair map is injective and preserves products](word-pair-language-embedding.md)
- [Effective encoding over a non-unary alphabet](effective-language-encoding.md)
- [Codes under semigroup morphisms](codes-under-semigroup-morphisms.md)

## Sources

- Juhani Karhumäki and Aleksi Saarela, [*The Unique Decipherability in the Monoid of Regular Languages is Undecidable*](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), *Fundamenta Informaticae* 110 (2011), §2, opening definition and Theorem 2.1. The automata specify the effective presentation here.
