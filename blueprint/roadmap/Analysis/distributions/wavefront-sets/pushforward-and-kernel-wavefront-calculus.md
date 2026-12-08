# Pushforward and Schwartz kernel wavefront calculus

Let $X \subseteq \mathbb{R}^{n_1}$ and $Y \subseteq \mathbb{R}^{n_2}$ be open sets and $K \in \mathcal{D}'(X \times Y)$ the Schwartz kernel of a continuous linear operator $\mathcal{K} \colon C_c^\infty(Y) \to \mathcal{D}'(X)$. Wavefront conditions on $K$ govern both extension of $\mathcal{K}$ to compactly supported distributions and pushforward along proper smooth maps.

Define the twisted wavefront relation and boundary slices of $K$ by

$$
\mathrm{WF}'(K) = \{(x, \xi; y, -\eta) : (x, y; \xi, \eta) \in \mathrm{WF}(K)\},
$$

$$
\mathrm{WF}_X(K) = \{(x, \xi) \in T^*X \setminus 0 : \exists y \in Y,\ (x, y; \xi, 0) \in \mathrm{WF}(K)\},
$$

$$
\mathrm{WF}'_Y(K) = \{(y, \eta) \in T^*Y \setminus 0 : \exists x \in X,\ (x, y; 0, -\eta) \in \mathrm{WF}(K)\}.
$$

1. **Kernel action.** For any $u \in \mathcal{E}'(Y)$ satisfying $\mathrm{WF}(u) \cap \mathrm{WF}'_Y(K) = \emptyset$, the operator $\mathcal{K} u \in \mathcal{D}'(X)$ is defined as the unique extension from $C_c^\infty(Y)$ that is sequentially continuous for convergence in $\mathcal{D}'_\Gamma(Y)$, with supports in a fixed compact set, for every closed cone $\Gamma$ with $\Gamma \cap \mathrm{WF}'_Y(K) = \emptyset$, and obeys

    $$
    \mathrm{WF}(\mathcal{K} u) \subseteq \mathrm{WF}_X(K) \cup (\mathrm{WF}'(K) \circ \mathrm{WF}(u)),
    $$

    where the relation composition is

    $$
    \mathrm{WF}'(K) \circ S = \{(x, \xi) \in T^*X \setminus 0 : \exists (y, \eta) \in S,\ (x, \xi; y, \eta) \in \mathrm{WF}'(K)\}.
    $$

2. **Proper pushforward.** Let $f \colon X \to Y$ be a $C^\infty$ map and $u \in \mathcal{D}'(X)$ be such that $f|_{\operatorname{supp}(u)} \colon \operatorname{supp}(u) \to Y$ is proper. Defining the pushforward $f_* u \in \mathcal{D}'(Y)$ by $\langle f_* u, \psi \rangle = \langle u, \psi \circ f \rangle$ for $\psi \in C_c^\infty(Y)$ (a special case of kernel pairing with the graph delta), its wavefront set satisfies

    $$
    \mathrm{WF}(f_* u) \subseteq \{(y, \eta) \in T^*Y \setminus 0 : \exists x \in f^{-1}(y),\ (x, (df_x)^t \eta) \in \mathrm{WF}(u) \cup (\operatorname{supp}(u) \times \{0\})\}.
    $$

## Depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Schwartz kernel theorem](../oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [Hörmander topology on distributions with prescribed wavefront cone](hormander-topology-on-distributions-with-wavefront-bound.md)

## Proof depends on

- [Schwartz kernel theorem](../oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)
- [Wavefront set of a distributional tensor product](wavefront-set-of-tensor-product.md)
- [Pullback of distributions and wavefront set bound](pullback-of-distributions-and-wavefront-set.md)
- [Hörmander's wavefront multiplication criterion](hormander-wavefront-multiplication-criterion.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorems 8.2.12, 8.2.13, and 8.2.14, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 7, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
