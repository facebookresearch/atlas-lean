# Truncation and extension of symmetric monoidal Segal spaces

Let $A$ be a covariant diagram of $n$-fold Segal spaces on finite pointed sets, for a finite $n\ge0$. Write $A_m$ for the value at the pointed set with $m$ nonbasepoint labels. Suppose the single-label comparisons $A_m\to A_1^m$ are levelwise weak equivalences for all $m\ge0$. For $0\le k\le n$, define the truncation at each arity by setting the last $n-k$ categorical indices to zero. Define the extension by adding one constant last direction. In formulas, for nonnegative indices,

$$
(\tau_k A_m)_{i_1,\ldots,i_k}=(A_m)_{i_1,\ldots,i_k,0,\ldots,0},
\qquad
(\epsilon A_m)_{i_1,\ldots,i_n,j}=(A_m)_{i_1,\ldots,i_n}.
$$

All faces and degeneracies in the added direction are identities. Apply the same operations to the maps of the diagram. Both diagrams are special, of heights $k$ and $n+1$ respectively: their single-label comparisons are the truncations and extensions of the original ones under the product identifications, also for the empty product. Both preserve completeness when $A$ is complete.

In particular, for complete $A$, the $k=0$ diagram takes the maximal groupoidal core at each arity. To obtain these cores from a noncomplete presentation, first complete the diagram. Truncation before completion need not give the same result up to equivalence.

## Depends on

- [All-arity operations of a special Γ diagram](gamma-operation-spans.md)
- [Completion preserves special Γ diagrams](gamma-completion.md)
- [The maximal core represents derived maps out of constant diagrams](mapping-spaces-from-constant-diagrams.md)
- [The maximal core preserves equivalences and products](maximal-core-preserves-equivalences-and-products.md)

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), *Algebraic & Geometric Topology* 19 (2019), 533–655, §§2.4.1–2.4.2 including the warning on completion, Remark 2.15 and Lemma 2.16 (pp. 558–559), and Example 3.9 (pp. 568–569).
