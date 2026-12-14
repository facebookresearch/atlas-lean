# Super-logarithmic static cell-probe lower bounds for explicit problems

Does there exist an explicit static data structure problem for which every cell-probe structure using linear space and logarithmic word size needs $\omega(\log N)$ probes per query, where $N$ is the input length in bits? The strongest bounds in the cited refereed sources are $\Omega(\log N)$.

**Model.** A static data structure problem is a function $f : \mathcal{D} \times \mathcal{Q} \to \{0,1\}$, with inputs $\mathcal{D} \subseteq \{0,1\}^N$ and a set of queries $\mathcal{Q}$. A static cell-probe structure for $f$ with space $S$, word size $w$ and query time $t$ stores each $D \in \mathcal{D}$ in $S$ cells of $w$ bits and answers each $q \in \mathcal{Q}$ by adaptively probing at most $t$ cells, all computation being free ([Static cell-probe structure with space $S$ and query time $t$](../amortized-persistent-and-concurrent-structures/cell-sampling-and-range-counting-lower-bounds/static-cell-probe-structure.md)). A family $(f_N)_{N \ge 1}$ is explicit if $|\mathcal{Q}_N| \le N^{O(1)}$ and $f_N(D,q)$ is computable in time polynomial in $N$.

**Question.** Is there an explicit family $(f_N)$ such that for every constant $c$, every static cell-probe structure for $f_N$ with word size $w = \Theta(\log N)$ and space $Sw \le cN$ bits has query time $t = \omega(\log N)$? The analogous question with space $S = N^{O(1)}$ asks for a stronger statement.

## Depends on

- [Static cell-probe structure with space $S$ and query time $t$](../amortized-persistent-and-concurrent-structures/cell-sampling-and-range-counting-lower-bounds/static-cell-probe-structure.md)

## Proof depends on

None.

## What would settle it

- A positive answer: an explicit problem with a proof that linear-space structures with logarithmic words need $\omega(\log N)$ probes.
- A negative answer: a proof that every explicit family as above admits structures with linear space, logarithmic words and $O(\log N)$ query time.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Counting arguments show that most functions, which are not explicit, need much larger query time at linear space, so the difficulty lies in explicitness. Larsen proves $t = \Omega(\log N)$ for evaluating a polynomial over a large finite field with linear space, the strongest static bound at linear space in the cited refereed sources. Dvir, Golovnev and Weinstein show that, for linear data structures in the group model, an explicit bound $t \ge \omega(\log^2 n)$ against space $(1+\varepsilon)n$ would yield semi-explicit rigid matrices with parameters beyond the state of the art, a barrier for strong static lower bounds. Static structures also correspond to asymmetric communication protocols ([Static cell-probe structures yield asymmetric protocols](../../../TheoryOfComputation/communication-complexity/asymmetric-communication-and-static-data-structures/cell-probe-to-asymmetric-protocol.md)).

## Sources

- P. B. Miltersen, "Cell probe complexity – a survey", in Advances in Data Structures, Workshop at FSTTCS (1999).
- K. G. Larsen, "Higher cell probe lower bounds for evaluating polynomials", Proceedings of the 53rd IEEE Symposium on Foundations of Computer Science (2012).
- Z. Dvir, A. Golovnev and O. Weinstein, "Static data structure lower bounds imply rigidity", Proceedings of the 51st ACM Symposium on Theory of Computing (2019); [arXiv:1811.02725v1](https://arxiv.org/abs/1811.02725v1).
