# Reachability sets of Hack's comparison nets

Let $C,D,E$ be Hack's comparison nets for two marked Petri nets $A,B$ on the same $r$ indexed places. Write $R(X)$ for the reachability set of $X$. For $S\subseteq\mathbb N^r$ and $u\in\mathbb N^3$, write $S[u]=\{(m,u):m\in S\}$, appending the token counts at $a,b,s$ in that order. Let $0_r$ be the zero marking on the original places. Then

$$
R(C)=\{(0_r,0,0,1)\}\cup R(A)[(1,0,0)]\cup R(B)[(0,1,0)],
$$

$$
R(D)=R(C)\cup R(B)[(0,0,0)],
$$

$$
R(E)=R(D)\cup R(A)[(0,0,0)].
$$

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)
- [Hack's comparison nets](hack-comparison-nets.md)
- [Marking equivalence of Petri nets](marking-equivalence.md)

## Proof depends on

None.

## Sources

- Michel Henri Theodore Hack, [*Decidability Questions for Petri Nets*](https://dspace.mit.edu/server/api/core/bitstreams/a55d3a10-0dfc-476c-a56e-282be9357f75/content), MIT PhD thesis, 1976, §7.4, proof of Theorem 7.3, pp. 122–124, in particular the three reachability set formulas on p. 124.
