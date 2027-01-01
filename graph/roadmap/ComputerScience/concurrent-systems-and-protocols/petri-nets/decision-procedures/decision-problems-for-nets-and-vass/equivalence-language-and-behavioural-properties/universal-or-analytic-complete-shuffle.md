# The blind-counter shuffle is universal or analytic-complete

Equip each space of infinite words with the product topology of the discrete alphabet. A subset of $\Gamma^\omega$ is analytic if it is the projection onto $\Gamma^\omega$ of a closed subset of $\Gamma^\omega\times\mathbb N^\omega$, with $\mathbb N$ discrete. An analytic $U\subseteq\Sigma^\omega$ is $\boldsymbol{\Sigma}^1_1$-complete if for every finite alphabet $\Gamma$ with at least two letters and every analytic $E\subseteq\Gamma^\omega$ there is a continuous $f:\Gamma^\omega\to\Sigma^\omega$ with $E=f^{-1}(U)$. Let $\Sigma$ be a finite alphabet with at least two letters. Suppose $L_1,L\subseteq\Sigma^\omega$ are accepted by real-time Büchi one-blind-counter automata and $L_1$ is $\boldsymbol{\Sigma}^1_1$-complete. Set $S=\operatorname{Sh}(L_1,\Sigma^\omega)\cup\operatorname{Sh}(\Sigma^\omega,L)$. If $L=\Sigma^\omega$, then $S=\Sigma^\omega$; if $L\ne\Sigma^\omega$, then $S$ is $\boldsymbol{\Sigma}^1_1$-complete.

## Depends on

- [Real-time Büchi blind-counter automata](../../../../../../TheoryOfComputation/omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-petri-nets/real-time-buchi-blind-counter-automata.md) at $k=1$.
- [Alternating shuffle of ω-languages](shuffle-of-omega-languages.md)

## Proof depends on

- [A one-blind-counter automaton for a union of two shuffles](one-blind-counter-shuffle-construction.md)

## Sources

- Olivier Finkel and Michał Skrzypczak, "On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words", Fundamenta Informaticae 183(3–4) (2021), doi:10.3233/FI-2021-2088, arXiv:2107.04025v2, Section 8.3, proof of Theorem 8.9, pp. 272–273.
