# Kidney exchange pools, allocations and individual rationality

An *exchange pool* is a finite set $V$ of incompatible patient–donor pairs. Its *compatibility graph* $D(V)$ is the directed graph on $V$ with an edge $(u, v)$, for distinct $u, v$, exactly when the donor of $u$ is compatible with the patient of $v$. An *exchange* is a cycle of $D(V)$: a list $v_1, \dots, v_l$ of $l \ge 2$ distinct pairs with $(v_i, v_{i+1})$ an edge for $i < l$ and $(v_l, v_1)$ an edge; its *size* is $l$. An *allocation* is a set of exchanges with no pair in two of them, and $M(V')$ denotes the pairs of $V' \subseteq V$ that belong to an exchange of $M$. Fix a size limit $k \ge 2$ and consider allocations whose exchanges have size at most $k$: such an allocation $M$ is *$k$-efficient* if no such allocation $M'$ has $|M'(V)| > |M(V)|$, and *$k$-maximal* if no such allocation $M'$ has $M'(V) \supsetneq M(V)$. Every $k$-efficient allocation is $k$-maximal.

A *kidney exchange program* has finitely many hospitals $h$ with pairwise disjoint pools $V_h$, and the underlying compatibility graph is $D(V)$ for $V = \bigcup_h V_h$. An allocation $M$ in $V$ is *individually rational* if no hospital $h$ has an allocation $M_h$ in its own pool $V_h$ (within the size limit) with $|M_h(V_h)| > |M(V_h)|$.

## Expansion

Statement prerequisites:

None: the model uses only finite sets and directed graphs given by an edge relation.

Proof prerequisites:

None: a definition has no proof. That every $k$-efficient allocation $M$ is $k$-maximal holds because the pools are finite: an allocation $M'$ within the size limit with $M'(V) \supsetneq M(V)$ would have $|M'(V)| > |M(V)|$, which $k$-efficiency rules out.

## Sources

- Itai Ashlagi and Alvin E. Roth, "Free riding and participation in large scale, multi-hospital kidney exchange", Theoretical Economics 9 (2014), 817–863, Sections 2.1–2.2. <https://doi.org/10.3982/TE1357>
