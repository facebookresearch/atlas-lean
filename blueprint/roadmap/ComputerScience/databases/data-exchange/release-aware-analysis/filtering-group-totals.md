# When a filter can use group totals

A filter can select whole group totals instead of rows when it gives the same decision on every row of each group. Mixing two decisions inside one group can lose the information the filter needs.

Let $I$ be a finite set of row occurrences, $h:I\to K$ a group key, $w:I\to\mathbb N$ a weight, and $P:I\to\{0,1\}$ a row predicate. Let $B:h(I)\to\{0,1\}$ satisfy $P(i)=B(h(i))$ for every $i$. Writing $s(k)=\sum_{i:h(i)=k}w(i)$, one has

$$
 \sum_{i\in I}P(i)w(i)=\sum_{k\in h(I)}B(k)s(k).
$$

In the fibers and sums, $k$ ranges over observed keys; an empty sum is zero. The hypothesis holds for a fixed time and purpose if the group key is the unit and eligibility depends only on the unit. For counts take every weight to be one. It need not hold for a group defined by measurement type alone.

## Proof idea

Partition occurrences by $h$. Within a fiber, replace $P(i)$ by the common value $B(k)$ and factor it out of the finite sum. No statistical independence or sampling assumption is involved.

## Failure without the hypothesis

One group contains an eligible row of weight four and an ineligible row of weight six. Filtering rows gives four; discarding the whole group gives zero and keeping it gives ten. There is no Boolean group decision producing four. This is not a claim that every aggregate or every predicate commutes with grouping.

## Depends on

- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Proof depends on

- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Sources

- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definition 3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): on natural-number annotations projection adds over a fiber, and selection multiplies by a zero-or-one value. Take the weights as annotations; a predicate constant on a fiber can be taken outside that fiber's sum.
- [PostgreSQL 16, §§7.2.2–7.2.3, `WHERE`, `GROUP BY` and `HAVING`](https://www.postgresql.org/docs/16/queries-table-expressions.html): rows are filtered before grouping; a group-level condition selects whole groups. The displayed finite-sum identity specializes this distinction to additive weights. It uses zero for the empty sum, not SQL's `SUM` of no rows.
