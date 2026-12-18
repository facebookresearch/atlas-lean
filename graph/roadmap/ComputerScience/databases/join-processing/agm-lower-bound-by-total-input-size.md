# AGM lower bound in terms of the total number of input tuples

Let $Q = R_1(A_1) \bowtie \cdots \bowtie R_m(A_m)$ be a full natural join with $m \ge 1$.
Here $A_i$ is the attribute set of $R_i$, and attribute domains are countably infinite.
Write $\sigma$ for the set of relation names in $Q$, $|Q| = \sum_{i=1}^m |A_i|$ for its size
and $\rho^*(Q)$ for its minimum fractional edge cover weight. Assume $|\sigma| \le |Q|$,
as in the size comparison following Lemma 4.

For every natural number $N_0$ there is a finite database $D$ on $\sigma$ with at least $N_0$
input tuples in total, counted as $|D| = \sum_{R \in \sigma}|R(D)|$, whose set $Q(D)$ of
answers satisfies

$$
|Q(D)| \ge \left(\frac{|D|}{|Q|}\right)^{\rho^*(Q)}.
$$

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Full natural join](full-join.md)

## Proof depends on

- [Tightness of the AGM bound for an optimal fractional edge cover](agm-tightness-for-an-optimal-cover.md)

## Sources

- A. Atserias, M. Grohe and D. Marx, [*Size Bounds and Query Plans for Relational Joins*](http://www.cs.bme.hu/~dmarx/papers/atserias-sicomp2013-joins.pdf), SIAM J. Comput. 42(4) (2013), §1, p. 1739; §2, p. 1741; §3.1, the implication from (1) to (4) of Theorem 1 following Lemma 4, p. 1744.
