# Reducing word pairs to regular languages

Let $A=\{a,b\}$ and $B=\{c,d\}$ be disjoint. Fix a finite alphabet $\Sigma$ of size at least two, with letters numbered from $0$ to $|\Sigma|-1$.

There is a computable many-one reduction from the code problem in $A^*\times B^*$ to the code problem for regular languages over $\Sigma$. More explicitly, a total computable function $F$ sends a finite list $p$ of word pairs to a finite list of encoded deterministic finite automata over $\Sigma$. For every $p$,

$$
\{(u,t):(u,t)\text{ occurs in }p\}\text{ is a code}
\quad\Longleftrightarrow\quad
\{\mathcal L(D):D\text{ occurs in }F(p)\}\text{ is a code}.
$$

Here $\mathcal L(D)$ denotes the language accepted by $D$. On the left the product concatenates both coordinates separately. On the right it concatenates languages, taking all possible concatenations of a word from each factor. In both cases a code means that distinct nonempty finite sequences of generators have different products. The sets ignore repetitions, including different automata accepting the same language; the empty list is allowed.

## Depends on

- [Codes in a semigroup](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-code.md)
- [Encoded deterministic finite automata](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/language.md)

## Proof depends on

- [The word-pair map is injective and preserves products](word-pair-language-embedding.md)
- [Effective encoding over a non-unary alphabet](effective-language-encoding.md)
- [Codes under semigroup morphisms](codes-under-semigroup-morphisms.md)

## Sources

- Juhani Karhumäki and Aleksi Saarela, [*The Unique Decipherability in the Monoid of Regular Languages is Undecidable*](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), *Fundamenta Informaticae* 110 (2011), §2, the reduction by equation (1), Lemma 2.2 and the proof of Theorem 2.1. Lists and encoded automata fix the input conventions here.
