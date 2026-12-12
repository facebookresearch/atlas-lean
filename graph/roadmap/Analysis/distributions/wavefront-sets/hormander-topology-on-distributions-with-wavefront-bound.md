# Hörmander topology on distributions with prescribed wavefront cone

Let $U \subseteq \mathbb{R}^n$ ($n \ge 1$) be open and let $\Gamma \subseteq U \times (\mathbb{R}^n \setminus \{0\})$ be a closed conic subset. The space $\mathcal{D}'_\Gamma(U)$ of distributions $u \in \mathcal{D}'(U)$ with $\mathrm{WF}(u) \subseteq \Gamma$ carries a sequential topology finer than the weak-* topology in which $C_c^\infty(U)$ is sequentially dense.

A sequence $(u_j)_{j \ge 1}$ in $\mathcal{D}'_\Gamma(U)$ converges to $u \in \mathcal{D}'_\Gamma(U)$ in $\mathcal{D}'_\Gamma(U)$ if:

1. $u_j \to u$ weakly in $\mathcal{D}'(U)$ (that is, $\langle u_j, \psi \rangle \to \langle u, \psi \rangle$ for every $\psi \in C_c^\infty(U)$); and

2. for every $\varphi \in C_c^\infty(U)$, every closed cone $V \subseteq \mathbb{R}^n \setminus \{0\}$ satisfying $(\operatorname{supp}(\varphi) \times V) \cap \Gamma = \emptyset$, and every integer $N \ge 0$,

    $$
    \sup_{\xi \in V} (1 + |\xi|)^N |\widehat{\varphi u_j}(\xi) - \widehat{\varphi u}(\xi)| \longrightarrow 0 \qquad \text{as } j \to \infty.
    $$

Equivalently, condition (2) may be stated with uniform boundedness of $(1 + |\xi|)^N |\widehat{\varphi u_j}(\xi)|$ on $V$ together with weak convergence in $\mathcal{D}'(U)$. Every $u \in \mathcal{D}'_\Gamma(U)$ is the limit in $\mathcal{D}'_\Gamma(U)$ of a sequence in $C_c^\infty(U)$.

## Depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Projection, conic closedness, and microlocal localization of wavefront sets](wavefront-set-projection-and-localization.md)

## Proof depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Projection, conic closedness, and microlocal localization of wavefront sets](wavefront-set-projection-and-localization.md)
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Definition 8.2.2 and Theorem 8.2.3, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
