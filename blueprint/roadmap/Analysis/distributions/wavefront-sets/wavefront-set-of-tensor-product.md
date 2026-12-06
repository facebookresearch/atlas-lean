# Wavefront set of a distributional tensor product

Let $X \subseteq \mathbb{R}^{n_1}$ and $Y \subseteq \mathbb{R}^{n_2}$ be nonempty open sets and let $u \in \mathcal{D}'(X)$, $v \in \mathcal{D}'(Y)$. The wavefront set of the tensor product $u \otimes v \in \mathcal{D}'(X \times Y)$ is controlled by the wavefront sets and supports of $u$ and $v$.

Decompose $T^*(X \times Y) \setminus 0$ into covectors $(x, y; \xi, \eta)$ with $(\xi, \eta) \neq (0, 0)$, separating the region where both $\xi$ and $\eta$ are nonzero from the two cases where one fiber covector vanishes.

**Theorem.** For all $u \in \mathcal{D}'(X)$ and $v \in \mathcal{D}'(Y)$, the tensor product $u \otimes v \in \mathcal{D}'(X \times Y)$ satisfies

$$
\mathrm{WF}(u \otimes v) \subseteq (\mathrm{WF}(u) \times \mathrm{WF}(v)) \cup ((\operatorname{supp}(u) \times \{0\}) \times \mathrm{WF}(v)) \cup (\mathrm{WF}(u) \times (\operatorname{supp}(v) \times \{0\})).
$$

Here each factor pair $(x, \xi; y, \eta)$ is reordered to $(x, y; \xi, \eta) \in T^*(X \times Y) \setminus 0$. In particular, when $u \in C^\infty(X)$ is smooth,

$$
\mathrm{WF}(u \otimes v) \subseteq (\operatorname{supp}(u) \times \{0\}) \times \mathrm{WF}(v).
$$

## Depends on

- [Tensor product of distributions](../oscillatory-integrals-and-kernels/tensor-product-of-distributions.md)
- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Projection, conic closedness, and microlocal localization of wavefront sets](wavefront-set-projection-and-localization.md)

## Proof depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Projection, conic closedness, and microlocal localization of wavefront sets](wavefront-set-projection-and-localization.md)
- [Paley–Wiener–Schwartz theorem](../oscillatory-integrals-and-kernels/paley-wiener-schwartz-theorem.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 8.2.9, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
