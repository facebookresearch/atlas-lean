# Concurrent games with imperfect information and protocols

Fix a set $I$ of players and a set $P$ of atomic propositions. A concurrent game structure with imperfect information (iCGS) over $I,P$ has the following data:

- A set $S$ of states with a distinguished initial state $s_0 \in S$, and a labelling $\pi:S\to\mathcal P(P)$.
- A finite nonempty action set $D$. A joint action $a\in D^I$ specifies the action $a_i$ of each player $i$.
- For each $i\in I$, an equivalence relation $\sim_i$ on $S$. The protocol assigns to each $i$ at each state $s$ a nonempty set $d(i,s)\subseteq D$ of available actions. If $s\sim_i t$, then $d(i,s)=d(i,t)$.
- A relation $T\subseteq S\times D^I\times S$. For every $s\in S$ and $a\in D^I$,

    $$
    (\exists t\in S,\ (s,a,t)\in T)\quad\Longleftrightarrow\quad
    (\forall i\in I,\ a_i\in d(i,s)).
    $$

The successor need not be unique. The definition does not require $S$ to be finite or $I$ or $P$ to be nonempty. For $I=\varnothing$ the joint action is the empty tuple and the availability condition is vacuous.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)
- [Power set of a subset of a fixed set](../../../../SetTheory/sets-functions-relations/power-set.md)

## Proof depends on

None.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2020), pp. 181–194, [doi:10.1145/3373718.3394784](https://doi.org/10.1145/3373718.3394784) (not read; unverified).
- Locators from [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), which was read: §2, Definition 2 and the paragraph on joint actions, PDF pp. 4–5.
