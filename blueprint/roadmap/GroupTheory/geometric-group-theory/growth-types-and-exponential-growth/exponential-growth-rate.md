# A finitely generated group has exponential growth type exactly when its growth rate exceeds one

Let $G$ be a finitely generated group with finite generating set $S$, growth function $\beta_{G,S}$ and growth rate $\varrho_{G,S}=\limsup_{n\to\infty}\beta_{G,S}(n)^{1/n}$. Then:

1. The sequence $\beta_{G,S}(n)^{1/n}$ converges to $\varrho_{G,S}=\inf_{n\ge1}\beta_{G,S}(n)^{1/n}$.
2. The rate $\varrho_{G,S}$ exceeds $1$ if and only if $\beta_{G,S}$ is quasi-equivalent to $r\mapsto e^r$.

**Proof sketch.** Write $B_S(n)$ for the word ball of radius $n$. Multiplication maps $B_S(m)\times B_S(n)$ onto $B_S(m+n)$: split a word of length at most $m+n$ after at most $m$ letters. These balls are finite, so $\beta_{G,S}(m+n)\le\beta_{G,S}(m)\beta_{G,S}(n)$. Since $\beta_{G,S}(n)\ge1$, the sequence $u_n=\log\beta_{G,S}(n)$ is subadditive and $u_n/n$ is bounded below by $0$ (with $0/0=0$). Apply the linked Fekete lemma with $e_n=n$ and $c=1$, and exponentiate, to obtain the convergence and infimum formula. When $\varrho_{G,S}>1$, this formula gives $\beta_{G,S}(n)\ge\varrho_{G,S}^n$; together with the bound by a free group this gives exponential growth type. Conversely, quasi-domination of an exponential function by $\beta_{G,S}$ gives an eventual exponential lower bound, and hence $\varrho_{G,S}>1$.

## Depends on

- [Growth rate of a finite generating family](../branch-and-thompson-groups/just-infinite-groups/growth-rate.md)
- [Growth function of a generating family](../growth-of-groups/growth.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Quasi-domination and quasi-equivalence of growth functions](quasi-domination-of-growth-functions.md)

## Proof depends on

- [Word balls of a finite generating family are finite](../growth-of-groups/finite-word-length-le.md), for the cardinality argument establishing submultiplicativity
- [Fekete's lemma with a general normalization](../../../StatisticalMechanics/random-cluster-model/free-energy-of-the-random-cluster-model/fkl-tendsto-div-of-subadditive.md), applied to $\log\beta_{G,S}(n)$ with normalization $e_n=n$
- [The growth of a group is bounded by that of the free group on its generators](growth-is-bounded-by-the-free-group.md)

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Proposition 5.4.1, parts 1 and 2, and Proposition 5.1.3, part 1.
