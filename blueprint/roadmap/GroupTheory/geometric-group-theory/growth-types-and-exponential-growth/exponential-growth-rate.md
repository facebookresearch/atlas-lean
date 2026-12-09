# A finitely generated group has exponential growth type exactly when its growth rate exceeds one

Let `$G$` be a finitely generated group with a finite generating family `$S$` indexed by `$\{0,\ldots,k-1\}$` for some `$k\in\mathbb N$`, natural-radius growth function `$\beta_{G,S}:\mathbb N\to\mathbb N$` counting closed word balls, and real growth rate `$\varrho_{G,S}=\limsup_{n\to\infty}\beta_{G,S}(n)^{1/n}$`. The roots use real exponentiation after casting the cardinalities to `$\mathbb R$`, with the convention `$1/0=0$`; limits are along natural numbers. The generating family may be empty, and the group may be finite. Then:

1. The sequence `$\beta_{G,S}(n)^{1/n}$` converges to `$\varrho_{G,S}=\inf_{n\ge1}\beta_{G,S}(n)^{1/n}$`, where the infimum ranges over positive natural numbers.
2. The rate `$\varrho_{G,S}$` exceeds `$1$` if and only if the extension `$r\mapsto\beta_{G,S}(\lceil r\rceil)$` to nonnegative real radii is quasi-equivalent to `$r\mapsto e^r$`.

## Expansion

Statement prerequisites:

- [Growth rate of a finite generating family](../branch-and-thompson-groups/just-infinite-groups/growth-rate.md)
- [Growth function of a generating family](../growth-of-groups/growth.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Quasi-domination and quasi-equivalence of growth functions](quasi-domination-of-growth-functions.md)

Proof prerequisites:

- [Word balls of a finite generating family are finite](../growth-of-groups/finite-word-length-le.md), for the cardinality argument establishing submultiplicativity
- [Fekete's lemma with a general normalization](../../../StatisticalMechanics/random-cluster-model/free-energy-of-the-random-cluster-model/fkl-tendsto-div-of-subadditive.md), applied to $\log\beta_{G,S}(n)$ with normalization $e_n=n$
- [The growth of a group is bounded by that of the free group on its generators](growth-is-bounded-by-the-free-group.md)

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Proposition 5.4.1, parts 1 and 2, and Proposition 5.1.3, part 1.
