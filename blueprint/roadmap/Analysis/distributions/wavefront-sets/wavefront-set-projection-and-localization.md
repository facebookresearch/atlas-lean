# Projection, conic closedness, and microlocal localization of wavefront sets

For every distribution $u \in \mathcal{D}'(U)$ on an open set $U \subseteq \mathbb{R}^n$ ($n \ge 1$), the wavefront set $\mathrm{WF}(u)$ is a closed conic subset of $T^*U \setminus 0$ whose base projection is precisely $\operatorname{sing\,supp}(u)$.

Let $\pi \colon U \times (\mathbb{R}^n \setminus \{0\}) \to U$ be the canonical projection $\pi(x, \xi) = x$. For all $u, v \in \mathcal{D}'(U)$, all $\psi \in C^\infty(U)$, and every multi-index $\alpha \in \mathbb{N}^n$:

1. **Conic closedness.** $\mathrm{WF}(u)$ is closed in $U \times (\mathbb{R}^n \setminus \{0\})$ and invariant under positive dilation $(x, \xi) \mapsto (x, t\xi)$ for $t > 0$.

2. **Projection onto singular support.**

    $$
    \pi(\mathrm{WF}(u)) = \operatorname{sing\,supp}(u).
    $$

    In particular, $\mathrm{WF}(u) = \emptyset$ if and only if $u \in C^\infty(U)$.

3. **Shrinking lemma and microlocal cutoff.** For every $w \in \mathcal{E}'(\mathbb{R}^n)$ and $\psi \in C_c^\infty(\mathbb{R}^n)$, $\Sigma(\psi w) \subseteq \Sigma(w)$; consequently, $\mathrm{WF}(\psi u) \subseteq \mathrm{WF}(u)$ for all $\psi \in C^\infty(U)$.

4. **Subadditivity and differentiation.** $\mathrm{WF}(u + v) \subseteq \mathrm{WF}(u) \cup \mathrm{WF}(v)$ and $\mathrm{WF}(\partial^\alpha u) \subseteq \mathrm{WF}(u)$.

## Depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Singular support of a distribution](singular-support-of-a-distribution.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)

## Proof depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Singular support of a distribution](singular-support-of-a-distribution.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)
- [Paley–Wiener–Schwartz theorem](../oscillatory-integrals-and-kernels/paley-wiener-schwartz-theorem.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Lemma 8.1.1 and Proposition 8.1.3, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
