# Weak nested data class memory automata are well-structured

Let $\mathcal A=\langle Q,\Sigma,\delta,q_0,F_L,F_G\rangle$ be a [nested data class memory automaton](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/nested-data-class-memory-automaton.md) of level $l$ over a nested data set $D$. A **forest configuration** is a pair $(q,F)$ of a state and a finite rooted forest $F$, up to isomorphism, with labels in $Q$ and levels at most $l$. If the support $\{d:f(d)\ne\bot\}$ of a class memory function $f$ contains with every node its ancestors, let $F_f$ be this support as a forest with the labels $f(d)$; the configuration $(q,f)$ then *has the form* $(q,F_f)$.

Write $(q,F)\to(q',F')$ if some configuration of the form $(q,F)$ has a move of $\mathcal A$, on some letter and some data value, to a configuration of the form $(q',F')$. Write $(q,F)\le(q',F')$ if $q=q'$ and $F$ [embeds](../../../Order/well-founded-orders/well-quasi-orders-and-partially-well-ordered-set/labelled-forests-of-bounded-depth.md) in $F'$.

1. The support of every configuration that is reachable from the initial one contains with every node its ancestors. A forest configuration $(q,F)$ is reachable from $(q_0,\varnothing)$ if and only if some configuration of the form $(q,F)$ is reachable from the initial configuration of $\mathcal A$.
2. The forest configurations with $\to$ and $\le$ are a [well-structured transition system](wsts.md) with [strong compatibility](strongly-compatible.md), the relation $\le$ is decidable, and the system has effective pred-basis.
3. If $\mathcal A$ is weak, that is, $F_L=Q$, then $\mathcal A$ accepts some data word if and only if for some $q\in F_G$ the state $(q,\varnothing)$ can be [covered](can-cover.md) from $(q_0,\varnothing)$.

Effective pred-basis is meant as on the page on the [decidability of coverability](../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md).

## Depends on

- [Nested data class memory automaton](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/nested-data-class-memory-automaton.md)
- [Well-structured transition systems](wsts.md)
- [Strong compatibility](strongly-compatible.md)
- [Covering](can-cover.md)
- [Labelled forests of bounded depth are well-quasi-ordered](../../../Order/well-founded-orders/well-quasi-orders-and-partially-well-ordered-set/labelled-forests-of-bounded-depth.md), for embeddings

## Proof depends on

- [Labelled forests of bounded depth are well-quasi-ordered](../../../Order/well-founded-orders/well-quasi-orders-and-partially-well-ordered-set/labelled-forests-of-bounded-depth.md)

## Expansion

Compare the order and the reduction with the proof of Theorem 9 of the source.

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and
  Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015,
  doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9 (not read; unverified), for the decidability of emptiness by a well-structured transition system.

The statement in this form and its proof are derived here.
