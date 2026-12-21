# Event structure

An event structure consists of a set $E$ of events, a partial order $\le$ on $E$ called the causal order, and a symmetric, irreflexive relation $\#$ on $E$ called conflict. For each $e\in E$, the set $\{f\in E:f\le e\}$ is finite. Conflict propagates along the causal order: for all $e,f,g\in E$, if $e\mathrel{\#}f$ and $f\le g$, then $e\mathrel{\#}g$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jérémie Chalopin and Victor Chepoi, "1-Safe Petri Nets and Special Cube Complexes: Equivalence and Applications", ACM Transactions on Computational Logic 20(3) (2019), doi:10.1145/3322095, arXiv:1810.03395v2, Section 3.1, p. 5.
