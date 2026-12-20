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

- [Natural join queries, their hypergraphs and fractional edge covers](../../../join-processing/natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Full natural join](../../../join-processing/full-join.md)

## Proof depends on

- [Tightness of the AGM bound for an optimal fractional edge cover](agm-tightness-for-an-optimal-cover.md)

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), author version [arXiv:1711.03860v1](https://arxiv.org/abs/1711.03860v1), §1, p. 3; §2, p. 5; §3.1, Lemma 4 and the comparison in the proof of (1) implying (4) of Theorem 1, pp. 7–8.
