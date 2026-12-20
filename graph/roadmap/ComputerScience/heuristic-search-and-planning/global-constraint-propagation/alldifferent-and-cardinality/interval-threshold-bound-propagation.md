# Bound propagation through interval thresholds

Let $d\ge 1$ be an integer and let $X$ have nonempty domain $D\subseteq\{1,\dots,d\}$. Write $p=\min D$ and $q=\max D$ for its starting bounds. Fix integers $1\le l\le u\le d$ and let $J=[l,u]$ be the corresponding integer interval. Introduce Booleans $L,U,A$ and post

$$
L=1\iff X\le l-1,\qquad U=1\iff X\le u,\qquad A=1\iff(L=0\ \land\ U=1).
$$

When $l=1$, the first constraint simply fixes $L=0$.

**Lemma.** If $[p,q]\subseteq J$, bounds consistency on these constraints forces $A=1$ or detects failure. If $A=0$ is imposed and the two threshold Booleans are otherwise initially unrestricted, the fragment has the following effects at a common bounds-consistency fixpoint:

- If both endpoints are in $J$, propagation fails. This includes the singleton case $p=q\in J$.
- If $p\in J$ and $q>u$, propagation enforces $X>u$.
- If $q\in J$ and $p<l$, propagation enforces $X<l$.
- If neither endpoint is in $J$, this fragment alone changes neither bound.

## Depends on

- [Bounds consistency and range consistency](../bounds-and-range-consistency.md): the consistency enforced on the three constraints.

## Proof depends on

- [Generalized arc consistency](../generalized-arc-consistency.md): the support test for the Boolean conjunction, where integer bound supports are ordinary domain supports.

## Expansion

If $p\ge l$, the first threshold forces $L=0$; if $q\le u$, the second forces $U=1$. Together these force $A=1$, which is incompatible with an imposed $A=0$. If only $p$ is in $J$, the forced $L=0$ and the imposed $A=0$ force $U=0$. The second threshold then rules out all values at most $u$. If only $q$ is in $J$, the forced $U=1$ and the imposed $A=0$ force $L=1$. The first threshold then rules out all values at least $l$. Finally, any endpoint outside $J$ extends to a satisfying assignment of the three Booleans with $A=0$, so neither outside endpoint can be pruned by this fragment.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper, and T. Walsh, “Decompositions of All Different, Global Cardinality and Related Constraints,” [IJCAI 2009](https://www.ijcai.org/proceedings/2009/77), pp. 419–424. [arXiv:0905.3755v1](https://arxiv.org/pdf/0905.3755v1), §3, equations (3)–(4) and the endpoint-pruning step in the proof of Theorem 2 (PDF pp. 2–3).
