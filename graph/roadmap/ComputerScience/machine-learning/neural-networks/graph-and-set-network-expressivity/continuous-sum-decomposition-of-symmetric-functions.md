# Continuous sum-decomposition of permutation-invariant functions

Every continuous symmetric function of $M$ real variables is a continuous function of the sum of a continuous feature map, and in general the latent dimension must be at least the set size.

**Theorem (continuous sum-decomposition of symmetric functions).** Let $M \ge 1$ and let $f : [0,1]^M \to \mathbb{R}$ be continuous and invariant under permutations of its coordinates.

1. There are continuous maps $\phi : [0,1] \to \mathbb{R}^{N}$ with $N = M$ and $\rho : \mathbb{R}^{N} \to \mathbb{R}$ such that

$$
f(x_1, \dots, x_M) = \rho\Bigl( \sum_{i=1}^{M} \phi(x_i) \Bigr) \quad \text{for all } (x_1, \dots, x_M) \in [0,1]^M.
$$

2. For every $N < M$ there is a continuous permutation-invariant $f : [0,1]^M \to \mathbb{R}$ that admits no such decomposition with continuous $\phi : [0,1] \to \mathbb{R}^N$ and continuous $\rho$.

## Expansion

The positive part uses the power-sum embedding $\phi(x) = (x, x^2, \dots, x^M)$, whose sum determines the multiset by Newton's identities. The map from sorted tuples to power sums is continuous and injective on a compact set, so it is a homeomorphism onto its image; this makes $\rho$ continuous on the image, and $\rho$ extends to $\mathbb{R}^N$ because the image is compact. The negative part takes $f = \max$. If $\max$ had such a decomposition, the sum $\sum_i \phi(x_i)$ would be injective on the multisets of size $M$: two multisets with equal sums have the same maximum, replacing one copy of it by $0$ in both leaves the sums equal, and repeating this compares all entries. A continuous injective map from the multisets of size $M$ into $\mathbb{R}^N$ with $N < M$ would contradict invariance of domain. Pages needed: Newton's identities and continuity of polynomial roots, the homeomorphism between symmetric power sums and sorted tuples, and the invariance-of-domain obstruction.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Zaheer, S. Kottur, S. Ravanbakhsh, B. Poczos, R. Salakhutdinov and A. J. Smola, *Deep sets*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2017; numbering of arXiv:1703.06114v3, Theorem 7. <https://arxiv.org/abs/1703.06114v3>
- E. Wagstaff, F. Fuchs, M. Engelcke, I. Posner and M. A. Osborne, *On the limitations of representing functions on sets*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 6487-6494, 2019; numbering of arXiv:1901.09006v2, Theorems 4.1 and 4.3. <https://arxiv.org/abs/1901.09006v2>
