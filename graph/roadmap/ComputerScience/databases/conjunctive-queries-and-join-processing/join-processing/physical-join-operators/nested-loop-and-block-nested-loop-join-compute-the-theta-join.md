# Nested-loop and block nested-loop join compute the theta join

Let $A$ be a set of attributes and $D$ a set of values, and let $R$ and $S$ be finite sets of
attributes with $R \cap S = \varnothing$ (the attributes of the two inputs are renamed apart
beforehand, as for a Cartesian product). Let $r = (r_1, \dots, r_m)$ be a finite list of tuples
over $R$ and $s = (s_1, \dots, s_n)$ a finite list of tuples over $S$, where repetitions are
allowed and $m = 0$ or $n = 0$ is allowed. Let $\theta$ be an arbitrary join condition: any
predicate on pairs $(t, u)$ of a tuple $t$ over $R$ and a tuple $u$ over $S$, of any form (not
only equalities). Since $R \cap S = \varnothing$, such $t$ and $u$ are compatible, and their merge
$t \cdot u$ is the tuple over $R \cup S$ that agrees with $t$ on $R$ and with $u$ on $S$.

**Nested-loop join** with outer input $r$ and inner input $s$ runs over $i = 1, \dots, m$ and,
for each $i$, over $j = 1, \dots, n$, and emits $r_i \cdot s_j$ whenever $\theta(r_i, s_j)$ holds.
**Block nested-loop join** takes lists of blocks $(B_1, \dots, B_p)$ and $(C_1, \dots, C_q)$,
each block a finite list of tuples (possibly empty), whose concatenations are $r$ and $s$; for
each $k = 1, \dots, p$ and each $l = 1, \dots, q$ it runs over the tuples $t$ of $B_k$ and, for
each, over the tuples $u$ of $C_l$, and emits $t \cdot u$ whenever $\theta(t, u)$ holds.

Then:

1. **Set semantics.** The set of tuples emitted by nested-loop join is the theta join

    $$r \bowtie_\theta s = \{\, t \cdot u : t \text{ occurs in } r,\ u \text{ occurs in } s,\ \theta(t, u) \,\}.$$

2. **Bag semantics.** Counted with repetition, the emitted tuples consist of exactly one
   occurrence of $r_i \cdot s_j$ for each pair of positions $(i, j)$ with $\theta(r_i, s_j)$.
   Hence, writing $\mu_r(t)$ for the number of occurrences of $t$ in $r$ and $\mu_s(u)$ for that
   of $u$ in $s$, a tuple $w$ is emitted

    $$\sum_{\substack{(t,\, u)\ :\ t \cdot u = w,\ \theta(t, u)}} \mu_r(t)\, \mu_s(u)$$

   times, the sum running over the pairs $(t, u)$ of a tuple $t$ occurring in $r$ and a tuple
   $u$ occurring in $s$, each such pair counted once.

3. **Blocks.** For every splitting of $r$ and $s$ into blocks as above, block nested-loop join
   emits the same tuples as nested-loop join on $r$ and $s$, with the same multiplicities (in
   general in a different order), so items 1 and 2 hold for it as well.

## Depends on

- [Tuple](../../../relational-algebra/tuple.md)
- [Tuple over a schema](../../../relational-algebra/is-over.md)
- [Compatible tuples](../../../relational-algebra/compatible.md)
- [Merge of two tuples](../../../relational-algebra/merge.md)

## Proof depends on

- [Compatible tuples](../../../relational-algebra/compatible.md)
- [Merge of two tuples](../../../relational-algebra/merge.md)

## Related topics

- [Nested-loop join computes the occurrence join (bag semantics)](../coe-nested-loop-join.md) and
  [Block nested-loop join computes the occurrence join (bag semantics), for every partition of the inputs into blocks](../coe-block-nested-loop-join.md):
  the natural-join form of the same two algorithms, where the attribute sets may overlap and the
  condition is compatibility.

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 15
  slides (Query Processing), slide 15.25 (nested-loop join: the algorithm computes the theta join
  $r \bowtie_\theta s$ by testing every pair of tuples, and applies to any kind of join condition)
  and slide 15.27 (block nested-loop join: every block of the inner relation is paired with every
  block of the outer relation, and the pairs of tuples of the two blocks are tested in the same
  way). Slide PDF of 25 June 2019: <https://www.db-book.com/slides-dir/PDF-dir/ch15.pdf>
