# Unique decipherability of regular languages is undecidable over a binary alphabet

For every fixed finite alphabet $\Delta$ with at least two letters, no algorithm decides whether a given finite set of regular languages is uniquely decipherable under language concatenation. The input languages are specified by regular expressions, or equivalently by finite automata.

For languages over $\Delta$, the product is $KJ=\{uv:u\in K,\ v\in J\}$ and the identity is $\{\varepsilon\}$. Unique decipherability means that any two distinct finite sequences of the given **languages**, including the empty sequence, have distinct products. Thus the input set is being tested as a free generating set, not whether the generated submonoid has some free generating set.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The freeness problem for semigroups](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/the-freeness-problem-for-semigroups.md)
- [Language denoted by a regular expression](../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

- [Undecidability of freeness for pairs of binary words](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/freeness-of-3-3-natural-matrices-with-13.md)
- [A product-preserving injection from pairs of words to regular languages](pairs-of-words-to-regular-languages.md)
- [Homomorphic images of regular languages over finite alphabets are regular](../../../TheoryOfComputation/regular-languages/automata-and-expressions/closure-properties-of-regular-languages/hom-image.md)
- [Kleene's theorem](../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof

Use the pairs-of-binary-words part of the freeness theorem, renaming the two alphabets to $A=\{a,b\}$ and $B=\{c,d\}$. Given a finite input set of pairs, send each pair to its language $L(u,t)$. To check this reduction, let $h$ be the product-preserving injection from the source monoid $M$ into the target monoid $N$. The same factor labels can be used on both sides because $h$ is injective. Among nonempty sequences, evaluation in $N$ is $h$ of evaluation in $M$, so collisions agree in both directions.

The empty product must be treated separately: it is the identity of the ambient monoid, not necessarily the value given by $h$. If a nonempty source sequence $w$ has product $1_M$, then $w$ and $ww$ are distinct nonempty sequences with equal products. Conversely, if a nonempty source product $p$ has $h(p)=1_N$, then $h(1_M)h(p)=h(p)$ gives $h(1_M)=1_N$; injectivity now gives $p=1_M$. Thus empty-product collisions cannot change whether the set is uniquely decipherable. This gives the reduction over four letters without treating $L$ as unital.

To get a binary instance, replace $a,b,c,d$ by $00,01,10,11$, respectively, and extend by concatenation to a word map $f$. Reading two bits at a time makes $f$ injective. The direct image $K\mapsto f[K]$ is injective on languages, satisfies $f[KJ]=f[K]f[J]$, and takes $\{\varepsilon\}$ to itself. The image of a regular language is regular, and an expression for it is obtained by replacing each letter in the input expression by its block. This preserves and reflects unique decipherability, now including the empty product by unitality. Relabel the two bits by any two distinct letters of $\Delta$; the same direct-image argument gives the result over $\Delta$.

## Sources

- Juhani Karhumäki and Aleksi Saarela, "The unique decipherability in the monoid of regular languages is undecidable", *Fundamenta Informaticae* 110(1–4):197–200, 2011, doi:[10.3233/FI-2011-537](https://doi.org/10.3233/FI-2011-537); [author copy](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), p. 2, Lemma 2.1 (attributing the trace-monoid result to Chrobak and Rytter), and p. 3, Theorem 2.1 (reduction and binary alphabet).
- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO – Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); [arXiv:0808.3112v4](https://arxiv.org/abs/0808.3112v4), pp. 5–6, Claims 1.13–1.14 (code transfer and binary word maps), and pp. 37–38, Theorem 7.18 and Corollary 7.19 (the pairs-of-words prerequisite).
