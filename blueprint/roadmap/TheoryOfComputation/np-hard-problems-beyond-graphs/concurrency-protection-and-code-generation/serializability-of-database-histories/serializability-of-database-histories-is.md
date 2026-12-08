# SERIALIZABILITY OF DATABASE HISTORIES is NP-complete

An instance is a set $V$ of database variables, a collection of transactions $(R_i, W_i)$, $1 \le i \le n$, where the read set $R_i$ and the write set $W_i$ are subsets of $V$, and a history $H$: a permutation of all the $R_i$ and $W_i$ in which each $R_i$ occurs before the corresponding $W_i$. The question is whether some serial history $H'$ for the same transactions, in which each $R_i$ is immediately followed by $W_i$, is equivalent to $H$: it has the same live transactions and, for each live read, the same writer it reads from. With instances encoded as bitstrings and undecodable or malformed bitstrings as no-instances, this decision problem is in NP, and every problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIALIZABILITY OF DATABASE HISTORIES belongs to NP](serializability-of-database-histories-me.md), and [SAT reduces to SERIALIZABILITY OF DATABASE HISTORIES](sat-dec-poly-many-one-red-serializabilit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Serial histories of read-write transactions](is-serial.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SERIALIZABILITY OF DATABASE HISTORIES belongs to NP](serializability-of-database-histories-me.md)
- [SAT reduces to SERIALIZABILITY OF DATABASE HISTORIES](sat-dec-poly-many-one-red-serializabilit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR33]; Papadimitriou (1979), Theorem 1.
