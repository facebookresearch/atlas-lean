# Hörmander's wavefront multiplication criterion

Let $U \subseteq \mathbb{R}^n$ ($n \ge 1$) be open and let $u, v \in \mathcal{D}'(U)$. If the fiberwise sum $\mathrm{WF}(u) + \mathrm{WF}(v)$ does not intersect the zero section $U \times \{0\}$, then the distributional product $u \cdot v$ is canonically defined as the diagonal pullback $\Delta^*(u \otimes v)$ and obeys a sharp wavefront bound.

Write the fiberwise Minkowski sum of two subsets $A, B \subseteq T^*U \setminus 0$ as

$$
A + B = \{(x, \xi + \eta) \in T^*U : (x, \xi) \in A,\ (x, \eta) \in B\}.
$$

The Hörmander transversality condition is $(x, 0) \notin \mathrm{WF}(u) + \mathrm{WF}(v)$ for every $x \in U$; equivalently, there is no $(x, \xi) \in \mathrm{WF}(u)$ such that $(x, -\xi) \in \mathrm{WF}(v)$. Let $\Delta \colon U \to U \times U$ be the diagonal embedding $\Delta(x) = (x, x)$, whose normal set is $N_\Delta = \{(x, x; \xi, -\xi) : x \in U,\ \xi \neq 0\}$.

**Theorem.** Whenever $\mathrm{WF}(u) + \mathrm{WF}(v)$ avoids the zero section $U \times \{0\}$, the tensor product $u \otimes v$ satisfies $\mathrm{WF}(u \otimes v) \cap N_\Delta = \emptyset$, so the product $u \cdot v := \Delta^*(u \otimes v) \in \mathcal{D}'(U)$ is well-defined, extends ordinary pointwise multiplication on $C^\infty(U)$ by sequential continuity on $\mathcal{D}'_{\Gamma_1}(U) \times \mathcal{D}'_{\Gamma_2}(U)$ (for closed cones $\Gamma_1, \Gamma_2$ with $0 \notin \Gamma_1 + \Gamma_2$), and satisfies

$$
\mathrm{WF}(u \cdot v) \subseteq \mathrm{WF}(u) \cup \mathrm{WF}(v) \cup (\mathrm{WF}(u) + \mathrm{WF}(v)).
$$

## Depends on

- [Tensor product of distributions](../oscillatory-integrals-and-kernels/tensor-product-of-distributions.md)
- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Hörmander topology on distributions with prescribed wavefront cone](hormander-topology-on-distributions-with-wavefront-bound.md)
- [Pullback of distributions and wavefront set bound](pullback-of-distributions-and-wavefront-set.md)
- [Wavefront set of a distributional tensor product](wavefront-set-of-tensor-product.md)

## Proof depends on

- [Pullback of distributions and wavefront set bound](pullback-of-distributions-and-wavefront-set.md)
- [Wavefront set of a distributional tensor product](wavefront-set-of-tensor-product.md)
- [Hörmander topology on distributions with prescribed wavefront cone](hormander-topology-on-distributions-with-wavefront-bound.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 8.2.10, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
