# Hall intervals characterize bound support for ALLDIFFERENT

Let $n,d\ge 1$ be integers, let $D_i$ be a nonempty subset of $\{1,\dots,d\}$ for $1\le i\le n$, and write $R_i=[\min D_i,\max D_i]$ for its integer hull. For an integer interval $J\subseteq[1,d]$, write $m(J)$ for the number of indices $i$ with $R_i\subseteq J$, and $|J|$ for the number of integers in $J$. For an index $q$ and $v\in D_q$, a bound support for $X_q=v$ is a tuple of pairwise distinct integers $x_i\in R_i$ with $x_q=v$.

**Lemma.** There is a tuple of pairwise distinct integers $x_i\in R_i$ if and only if no nonempty interval $J\subseteq[1,d]$ is overloaded, that is, $m(J)\le |J|$ for every such interval. If there is no overloaded interval, then for every $1\le q\le n$ and every $v\in D_q$, the value $v$ lacks bound support for $X_q$ if and only if some Hall interval $J$ contains $v$ but does not contain $R_q$.

## Depends on

- [Hall and overloaded intervals](hall-and-overloaded-intervals.md): the interval counts and the two types of witness.
- [Bounds consistency and range consistency](../bounds-and-range-consistency.md): support in integer domain hulls.

## Proof depends on

- [Generalized arc consistency of ALLDIFFERENT by matchings](alldifferent-gac-matching-criterion.md): the matching formulation and the Hall condition for a matching covering all variables.

## Expansion

Use the hulls as domains in the value graph. An overloaded interval violates Hall's condition on the variables whose hulls lie in it. Conversely, if there is no matching covering all variables, Hall's theorem gives a set $S$ of variable indices whose union of hulls has fewer than $|S|$ values. Partition that union into its maximal consecutive integer intervals. Every hull indexed by $S$ lies in one component, since each hull is itself an interval. If every component had at most as many of these hulls as it had values, summing over the components would contradict the deficit. Thus one component is overloaded.

To test $X_q=v$, replace $R_q$ by the singleton $\{v\}$ and apply the first part. The count for any interval increases by one precisely when the interval contains $v$ but did not contain $R_q$. Because the original counts were within capacity, a new overload occurs exactly when that increase happens in an interval whose original count was already equal to its length.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper, and T. Walsh, “Decompositions of All Different, Global Cardinality and Related Constraints,” [IJCAI 2009](https://www.ijcai.org/proceedings/2009/77), pp. 419–424. [arXiv:0905.3755v1](https://arxiv.org/pdf/0905.3755v1), §2 for bound support and §3, proof of Theorem 1 (PDF p. 2), for the pruning characterization attributed there to Leconte. The argument above derives the characterization and states the overload case separately.
