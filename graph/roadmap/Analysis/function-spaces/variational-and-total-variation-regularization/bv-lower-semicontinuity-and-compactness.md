# Lower semicontinuity and compact embedding of $\mathrm{BV}(\Omega)$

Distributional total variation is lower semicontinuous under $L^1_{\mathrm{loc}}$ convergence, and bounded subsets of $\mathrm{BV}(\Omega)$ on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$ are precompact in $L^1(\Omega)$ (and in $L^q(\Omega)$ for $1 \le q < d/(d-1)$).

**Theorem.** Let $d \ge 1$ and let $\Omega \subseteq \mathbb{R}^d$ be a nonempty open set.

1. **Lower semicontinuity:** If $(u_n)_{n \ge 1} \subset \mathrm{BV}(\Omega)$ converges to $u$ in $L^1_{\mathrm{loc}}(\Omega)$, then

$$
\operatorname{TV}(u; \Omega) \le \liminf_{n \to \infty} \operatorname{TV}(u_n; \Omega).
$$

2. **Compactness:** Assume in addition that $\Omega \subset \mathbb{R}^d$ is a bounded open set with Lipschitz boundary. If $(u_n)_{n \ge 1}$ is bounded in $\mathrm{BV}(\Omega)$ (that is, $\sup_n (\|u_n\|_{L^1(\Omega)} + \operatorname{TV}(u_n; \Omega)) < \infty$), then there exist a subsequence $(u_{n_k})$ and a limit $u \in \mathrm{BV}(\Omega)$ such that $u_{n_k} \to u$ strongly in $L^q(\Omega)$ for every $1 \le q < d/(d-1)$ (all $1 \le q < \infty$ when $d = 1$) and $D u_{n_k} \rightharpoonup^* D u$ weakly-$*$ as finite Radon measures on $\Omega$.

## Expansion

Break the compactness theorem into four sub-results before proving it: (1) direct proof of $L^1_{\mathrm{loc}}$ lower semicontinuity from the supremum definition of $\operatorname{TV}$; (2) bounded linear extension of $\mathrm{BV}(\Omega)$ to compactly supported functions in $\mathrm{BV}(\mathbb{R}^d)$ across a Lipschitz boundary; (3) smooth mollification preserving uniform $W^{1,1}$ bounds together with Kolmogorov–Riesz / Rellich–Kondrachov $L^1$ precompactness; and (4) Gagliardo–Nirenberg–Sobolev embedding $\mathrm{BV}(\Omega) \hookrightarrow L^{d/(d-1)}(\Omega)$ and $L^p$ interpolation upgrading $L^1$ compactness to $1 \le q < d/(d-1)$.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)

## Proof depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)

## Sources

- L. C. Evans and R. F. Gariepy, [*Measure Theory and Fine Properties of Functions*](https://doi.org/10.1201/b18333), rev. ed., CRC Press, 2015: Section 5.2.
- L. Ambrosio, N. Fusco, and D. Pallara, [*Functions of Bounded Variation and Free Discontinuity Problems*](https://global.oup.com/academic/product/functions-of-bounded-variation-and-free-discontinuity-problems-9780198502456), Oxford University Press, 2000: Section 3.2.
