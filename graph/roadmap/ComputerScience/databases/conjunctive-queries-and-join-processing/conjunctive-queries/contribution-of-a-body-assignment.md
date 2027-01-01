# Contribution of a body assignment to the answer bag

Let $Q(\bar h)\mathrel{:-} A_1,\ldots,A_m$ be a conjunctive query without constants or inequalities over a finite relational schema. Each atom consists of a relation symbol and an ordered tuple of variables of its arity. Let $V$ be the set of variables occurring in the body. The head $\bar h$ is an ordered tuple from $V$. Variables may repeat in any tuple.

A bag database $D$ over a set of values $U$ assigns a natural number $D(B)$ to each ground fact $B$. Only finitely many facts have positive multiplicity. The active domain $\operatorname{adom}(D)$ consists of the values in those facts.

An assignment $\theta\colon V\to\operatorname{adom}(D)$ acts on tuples entry by entry and leaves relation symbols unchanged. It satisfies the body if $D(\theta(A_j))>0$ for every position $j$. Its **contribution**, when it satisfies the body, is a bag containing only the tuple $\theta(\bar h)$, with multiplicity

$$
w_Q(D,\theta)=\prod_{j=1}^{m} D(\theta(A_j)).
$$

Each position contributes a factor, even when several positions give the same ground fact. For $V=\varnothing$ the empty map is the unique assignment, and any nullary atoms still have to hold. An empty body gives the empty head and the empty product $1$.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md)
- [Satisfaction of a conjunctive-query body](conjunctive-queries-and-the-chandra-merlin-theor/satisfies.md), applied to the facts of positive multiplicity
- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md), with tuple positions as attributes

## Proof depends on

None.

## Sources

- [Sources for the definition of answer multiplicity](output-multiplicity-on-a-bag-database.md#sources)
