# Least-element encoding of a partition

**Definition (Berestycki, §2.1.1, p. 33, following Proposition 2.1).** Let $\pi$ be a partition of $\mathbb{N}=\{1,2,\ldots\}$, and let $B_\pi(i)$ be the block containing $i$. The least-element encoding of $\pi$ is the map $r_\pi\colon\mathbb{N}\to\mathbb{N}$ defined by

$$
r_\pi(i)=\min B_\pi(i).
$$

Two integers belong to the same block exactly when they have the same label under $r_\pi$: each block has one least element, and distinct blocks cannot share that element.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)

## Sources

- N. Berestycki, Recent progress in coalescent theory, *Ensaios Matemáticos* 16 (2009), §2.1.1, p. 33, discussion following Proposition 2.1, <https://arxiv.org/abs/0909.3985>.
