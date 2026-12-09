# Even-only $3$-cycles disconnect $\mathrm{Cay}(S_4, S)$ into two components of infinite diameter

Restricting the generator set on $S_4$ to the eight even $3$-cycles $S_{3\text{-cyc}}$ violates the generation hypothesis ($\langle S_{3\text{-cyc}} \rangle = A_4 \subsetneq S_4$), disconnecting $\mathrm{Cay}(S_4, S_{3\text{-cyc}})$ into $A_4$ and $S_4 \setminus A_4$ with infinite extended diameter.

Let $S_{3\text{-cyc}} \subseteq S_4$ be the conjugacy class of all $8$ three-cycles in $S_4$. Every $3$-cycle is an even permutation and $3$-cycles generate the alternating group $A_4$, which has index $2$ in $S_4$; hence $\langle S_{3\text{-cyc}} \rangle = A_4 \subsetneq S_4$.

Consequently, the $8$-regular undirected Cayley graph $\mathrm{Cay}(S_4, S_{3\text{-cyc}})$ is disconnected: it splits into exactly two isomorphic connected components of size $12$, namely $A_4$ and its odd coset $S_4 \setminus A_4$ (each of internal diameter $2$, with distance shell sizes $(1, 8, 3)$). No path joins an even permutation to an odd permutation, so the extended graph diameter is infinite:

$$\mathrm{ediam}\bigl(\mathrm{Cay}(S_4, S_{3\text{-cyc}})\bigr) = +\infty.$$

## Depends on

- [Alternating group on a finite set](../symmetric-groups/alternating-group.md)
- [The alternating group of a finite set with at least two elements has index two in the symmetric group](../symmetric-groups/order-of-alternating-group.md)
- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)

## Proof depends on

- [Alternating group on a finite set](../symmetric-groups/alternating-group.md)
- [The alternating group of a finite set with at least two elements has index two in the symmetric group](../symmetric-groups/order-of-alternating-group.md)
- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)

## Sources

- C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer (2001), Section 3.7, [DOI: 10.1007/978-1-4613-0163-9](https://doi.org/10.1007/978-1-4613-0163-9).
