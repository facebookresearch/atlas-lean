# Unique decipherability in language monoids

A sequence of languages represents a **language**, not a single word. Its product consists of all concatenations obtained by taking one word from each factor, in order. The question is whether two different sequences of generators can give exactly the same set of words. It is not a question about two ways to parse a particular word.

- [Undecidability for pairs of binary words](undecidability-for-word-pairs.md)
- [The language of a word pair](word-pair-language.md)
- [The word-pair map is injective and preserves products](word-pair-language-embedding.md)
- [Effective encoding over a non-unary alphabet](effective-language-encoding.md)
- [Codes under semigroup morphisms](codes-under-semigroup-morphisms.md)
- [Reducing word pairs to regular languages](word-pair-to-language-reduction.md)
- [Unique decipherability in the monoid of regular languages is undecidable](unique-decipherability-of-regular-languages.md)

## How the reduction works

Karhumäki and Saarela use two disjoint binary alphabets. In the language $L(u,t)$, the longest word over the first alphabet is $u$ and the longest over the second is $t$. A product concatenates the two coordinates independently: a subsequence of $uu'$ splits into a subsequence of $u$ followed by one of $u'$, and likewise for $tt'$. All mixed words are already present, and multiplying them by the empty word keeps them in the product. An injective word encoding takes the four letters down to a binary alphabet.

There is a distinction between preserving products and preserving the identity. In the notation of [the construction](word-pair-language.md), $L(\varepsilon,\varepsilon)=\{\varepsilon\}\cup X$, not the language identity $\{\varepsilon\}$. This is why the [code test](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-code.md) compares nonempty sequences. It also detects any ambiguity with the empty product: if a nonempty sequence has product equal to the identity, repeating it twice gives the same product.

## Scope

Karhumäki and Saarela contrast the result with the Sardinas–Patterson algorithm for finite sets of words (singleton languages) and report the decidability results of Choffrut and Karhumäki for finite and regular languages over a unary alphabet. The mixed part $X$ is infinite. In their concluding paragraph they leave open whether undecidability still holds when every input language must be finite.

## Sources

- Juhani Karhumäki and Aleksi Saarela, [*The Unique Decipherability in the Monoid of Regular Languages is Undecidable*](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), *Fundamenta Informaticae* 110 (2011), 197–200, §1 and §2, Lemmas 2.1–2.2, equation (1), Theorem 2.1 and the concluding paragraph. The authors attribute Lemma 2.1 to their reference [4], Marek Chrobak and Wojciech Rytter (not read; unverified).
- Julien Cassaigne and François Nicolas, [*On the decidability of semigroup freeness*](https://arxiv.org/abs/0808.3112v4), *RAIRO – Theoretical Informatics and Applications* (2012), arXiv:0808.3112v4, §§1.1–1.2 and §1.4.1, especially Definition 1.1 and Claim 1.13.
