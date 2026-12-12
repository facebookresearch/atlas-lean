# Wexler–Raz biorthogonality relations

Two Bessel Gabor systems $\mathcal{G}(g, \Lambda)$ and $\mathcal{G}(\gamma, \Lambda)$ form a dual frame pair on $L^2(\mathbb{R}^d)$ if and only if they satisfy the Wexler–Raz biorthogonality identities on the adjoint lattice $\Lambda^\circ$, characterizing all dual Gabor windows algebraically.

Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^{2d}$ be a full-rank lattice with covolume $|\Lambda| > 0$ and adjoint lattice $\Lambda^\circ$, and let $g, \gamma \in L^2(\mathbb{R}^d)$ be windows such that both $\mathcal{G}(g, \Lambda)$ and $\mathcal{G}(\gamma, \Lambda)$ are Bessel sequences in $L^2(\mathbb{R}^d)$. Then the following two conditions are equivalent:

1. $\mathcal{G}(g, \Lambda)$ and $\mathcal{G}(\gamma, \Lambda)$ are dual Gabor frames for $L^2(\mathbb{R}^d)$, meaning $S_{g, \gamma, \Lambda} = I_{L^2(\mathbb{R}^d)}$ (equivalently $f = \sum_{\lambda \in \Lambda} \langle f, \pi(\lambda) g \rangle \pi(\lambda) \gamma$ for all $f \in L^2(\mathbb{R}^d)$).
2. The windows $g$ and $\gamma$ satisfy the **Wexler–Raz biorthogonality relations** on $\Lambda^\circ$:

$$
|\Lambda|^{-1}\,\langle \gamma, \pi(\lambda^\circ) g \rangle_{L^2(\mathbb{R}^d)} = \delta_{\lambda^\circ, 0} \qquad \text{for all } \lambda^\circ \in \Lambda^\circ.
$$

In particular, setting $\lambda^\circ = 0$ forces $\langle \gamma, g \rangle = |\Lambda|$, and in the rectangular case $\Lambda = \alpha \mathbb{Z}^d \times \beta \mathbb{Z}^d$, the condition reads $(\alpha \beta)^{-d} \langle \gamma, M_{k / \alpha} T_{n / \beta} g \rangle = \delta_{k, 0} \delta_{n, 0}$ for all $k, n \in \mathbb{Z}^d$.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Adjoint lattice and Janssen representation](adjoint-lattice-and-janssen-representation.md)
- [Bessel sequences and analysis–synthesis operators](bessel-sequence-and-analysis-synthesis-operators.md)

## Proof depends on

- [Adjoint lattice and Janssen representation](adjoint-lattice-and-janssen-representation.md)
- [Bessel sequences and analysis–synthesis operators](bessel-sequence-and-analysis-synthesis-operators.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md)

## Sources

- J. Wexler and S. Raz, *Discrete Gabor expansions*, Signal Processing 21 (1990), 207–220, [doi:10.1016/0165-1684(90)90087-F](https://doi.org/10.1016/0165-1684(90)90087-F).
- A. J. E. M. Janssen, *Duality and biorthogonality for Weyl–Heisenberg frames*, J. Fourier Anal. Appl. 1 (1995), 403–436, Theorem A, [doi:10.1007/s00041-001-4017-4](https://doi.org/10.1007/s00041-001-4017-4).
- I. Daubechies, H. J. Landau, and Z. Landau, *Gabor time-frequency lattices and the Wexler–Raz identity*, J. Fourier Anal. Appl. 1 (1995), 437–478, [doi:10.1007/s00041-001-4018-3](https://doi.org/10.1007/s00041-001-4018-3).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 7, §7.3, Theorem 7.3.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- For arbitrary full-rank lattices: M. Gjertsen and F. Luef, *On the structure of multivariate Gabor systems and a result on Gaussian Gabor frames*, §2.1, Theorem 2.2(b) and Proposition 2.3, arXiv:2405.18125v2, [arXiv HTML](https://arxiv.org/html/2405.18125).
- K. Gröchenig and Yu. Lyubarskii, *Gabor (Super)Frames with Hermite Functions*, §2.1, (7)–(9) (the adjoint of $\alpha\mathbb{Z}^d \times \beta\mathbb{Z}^d$ is $\beta^{-1}\mathbb{Z}^d \times \alpha^{-1}\mathbb{Z}^d$, and covolumes are reciprocal), arXiv:0804.4613, [arXiv HTML](https://arxiv.org/html/0804.4613).
