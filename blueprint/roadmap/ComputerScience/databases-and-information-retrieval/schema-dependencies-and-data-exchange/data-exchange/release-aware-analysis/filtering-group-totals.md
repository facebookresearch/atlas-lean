# When a filter can use group totals

A row filter that gives the same decision on every row of a group selects that group's total.

Let $I$ be a finite set of row occurrences, $h:I\to K$ a group key, $w:I\to\mathbb N$ a weight, and $P:I\to\{0,1\}$ a row predicate. Let $B:h(I)\to\{0,1\}$ satisfy $P(i)=B(h(i))$ for every $i$. Writing $s(k)=\sum_{i:h(i)=k}w(i)$, for every observed key $k \in h(I)$,

$$
 \sum_{i:h(i)=k}P(i)w(i)=B(k)s(k).
$$

This is the instance over the natural numbers of the commutation of selection with projection for annotated relations: take the weights as annotations, $h$ as the projection and $P$ as the selection.

## Proof idea

Within the fiber of $k$, replace $P(i)$ by the common value $B(k)$ and factor it out of the finite sum.

## Depends on

- [Bag relations and bag relational algebra](../../../relational-model-and-query-languages/bags-and-nulls/bag-relations-and-bag-relational-algebra.md)
- [RA+ identities hold over every commutative semiring](../../provenance-and-incremental-maintenance/ra-identities-hold-over-every-commutative-semiring.md)

## Proof depends on

- [RA+ identities hold over every commutative semiring](../../provenance-and-incremental-maintenance/ra-identities-hold-over-every-commutative-semiring.md)

## Sources

- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definition 3.2 and Proposition 3.4](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): on natural-number annotations projection adds over a fiber, selection multiplies by a zero-or-one value, and the RA+ identities, including the commutation of selection with projection, hold over every commutative semiring.
