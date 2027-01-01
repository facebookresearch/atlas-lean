# Effective encoding over a non-unary alphabet

Let $A=\{a,b\}$ and $B=\{c,d\}$ be disjoint and put $\Gamma=A\cup B$. Fix any finite alphabet $\Sigma$ with at least two letters, numbered from $0$ to $|\Sigma|-1$.

There exist an injective word morphism $h:\Gamma^*\to\Sigma^*$ and a total computable function $D$ taking a pair $(u,t)\in A^*\times B^*$ to an encoded deterministic finite automaton over $\Sigma$ such that

$$
\mathcal L(D(u,t))=\{h(w):w\in L(u,t)\}
$$

for every pair, including pairs with empty coordinates. Here $h$ preserves concatenation and the empty word, $L(u,t)$ is the word-pair language over $\Gamma$, and $\mathcal L$ denotes the accepted language. The coding $h$ is fixed independently of the input pair. The automaton is the finite description of the regular language, not a list of its words.

## Depends on

- [The language of a word pair](word-pair-language.md)
- [Encoded deterministic finite automata](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/language.md)

## Proof depends on

- [Injectivity of the binary word encoding from a unary code](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/unary-hom-injective.md)
- [The unary code is primitive recursive](../../../TheoryOfComputation/undecidable-problems/undecidability-of-overlap-and-ambiguity-for-bina/primrec-unary-code.md)
- [Image under letter substitution](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/hom-image-eq-image.md)
- [Regularity of homomorphic images](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/hom-image.md)
- [Assembling an encoded DFA is primitive recursive](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/primrec-mk.md)

## Sources

- Juhani Karhumäki and Aleksi Saarela, [*The Unique Decipherability in the Monoid of Regular Languages is Undecidable*](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), *Fundamenta Informaticae* 110 (2011), §2, the effective embedding following Lemma 2.1, equation (1) and the alphabet encoding in the proof of Theorem 2.1. The automata fix the representation of regular languages here. The effectiveness requirement concerns the map from pairs to descriptions, not just the regularity of each image.
