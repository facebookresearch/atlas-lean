# The empty-tape output sets are recursively inseparable

Fix an effective coding of deterministic Turing machines by natural numbers. Let $T_1$ be the set of codes of machines that halt and return $1$ when run on the empty tape, and let $T_0$ be the set of codes of machines that halt and return $0$ on that tape. Machines that do neither belong to neither set. A separator of disjoint sets $A,B$ of codes is a set $C$ with $A\subseteq C$ and $B\cap C=\varnothing$. The sets are recursively inseparable if no such $C$ is decidable.

**Lemma.** The sets $T_1$ and $T_0$ are recursively inseparable.

## Proof

Suppose $C$ were a decidable separator. For each machine code $e$, one can effectively construct the code $f(e)$ of a machine that, on the empty tape, writes the encoding of $e$ and simulates machine $e$ on that input, returning the simulated output. Now build a machine $P$ that on input $e$ returns $0$ if $f(e)\in C$ and returns $1$ otherwise. Let $p$ be the code of $P$. If $f(p)\in C$, then $P$ returns $0$ on input $p$, so $f(p)\in T_0$, a contradiction. If $f(p)\notin C$, then $P$ returns $1$ on input $p$, so $f(p)\in T_1$, again a contradiction.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, *The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*, ICDT 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.15>. In <https://arxiv.org/html/1808.07767v2>, Definition 5.1 and Lemma 5.1.
