# The cone code with its apex word omitted

Let $\Delta$ be a finite simplicial complex on $[n]$ with at least one vertex, and let $v$ be a new vertex. The cone over $\Delta$ keeps every face and adds a copy of each face with $v$ adjoined. The **cone code** on $[n]\cup\{v\}$ consists of all faces of this cone except the singleton word $\{v\}$:

$$
K=\Delta\cup\{\sigma\cup\{v\}:\sigma\in\Delta\},\qquad \mathcal C_v(\Delta)=K\setminus\{\{v\}\}.
$$

## Remarks

Only the singleton is removed, not the other words containing $v$. For any vertex $i$ of $\Delta$, the word $\{i,v\}$ remains, so the downward closure of the code recovers $K$. A face disjoint from $\{v\}$ extends to a face of $K$ by adjoining $v$ exactly when it belongs to $\Delta$. Thus the link of the missing singleton in the generated complex is $\Delta$ itself.

## Depends on

- [Finite abstract simplicial complex](../rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Neural codes and their realizations](neural-codes-and-their-realizations.md)
- [Link](../rational-homology-of-simplicial-complexes/link.md)

## Proof depends on

## Sources

- Aaron Chen, Florian Frick and Anne Shiu, [*Neural codes, decidability, and a new local obstruction to convexity*](https://doi.org/10.1137/18M1186563), SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66. In [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2), see Definitions 2.7–2.9 (link, cone and generated complex), the proof of Theorem 4.3 (the deleted word), and §4.2 (the same construction without a sparsity restriction).
