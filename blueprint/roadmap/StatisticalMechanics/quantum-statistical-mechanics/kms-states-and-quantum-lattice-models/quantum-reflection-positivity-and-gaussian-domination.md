# Quantum reflection positivity and Gaussian domination

When a finite-torus quantum lattice Hamiltonian decomposes across a reflection plane as $H = A + \vartheta(A) - \sum_\alpha C_\alpha \vartheta(C_\alpha)$ with anti-linear reflection $\vartheta$, its Gibbs state is reflection positive and satisfies Gaussian domination.

Let $\mathcal{H} = \mathcal{H}_+ \otimes \mathcal{H}_-$ be a bipartite finite-dimensional Hilbert space with an anti-unitary reflection isomorphism $\Theta : \mathcal{H}_+ \to \mathcal{H}_-$ inducing the anti-linear $*$-isomorphism $\vartheta(A) = \Theta A \Theta^{-1}$ from $\mathcal{B}(\mathcal{H}_+)$ to $\mathcal{B}(\mathcal{H}_-)$. Let $H$ be a Hermitian Hamiltonian on $\mathcal{H}$ of the reflection-positive form

$$
H = A \otimes I + I \otimes \vartheta(A) - \sum_{\alpha=1}^{m} C_\alpha \otimes \vartheta(C_\alpha),
$$

where $A = A^* \in \mathcal{B}(\mathcal{H}_+)$ and $C_1, \dots, C_m \in \mathcal{B}(\mathcal{H}_+)$ (on a periodic torus $\mathbb{T}_L^d$ of even side $L$, this holds for the quantum Heisenberg antiferromagnet after rotating every odd-sublattice spin by $\pi$ around the $y$-axis).

**Theorem (Dyson–Lieb–Simon, 1978; Fröhlich–Israel–Lieb–Simon, 1978).**

1. (Quantum reflection positivity.) For every $\beta > 0$ and every operator $B \in \mathcal{B}(\mathcal{H}_+)$,

$$
\operatorname{tr}\Big((B \otimes \vartheta(B))\, e^{-\beta H}\Big) \ge 0.
$$

2. (Duhamel two-point reflection positivity and Gaussian domination.) Define the Duhamel inner product

$$
(X, Y)_\beta = \frac{1}{Z} \int_0^1 \operatorname{tr}\big(e^{-s\beta H} X^* e^{-(1-s)\beta H} Y\big)\, ds.
$$

Then $(B^*, \vartheta(B))_\beta \ge 0$ for every $B \in \mathcal{B}(\mathcal{H}_+)$ (in particular $(B, \vartheta(B))_\beta \ge 0$ for every Hermitian $B = B^* \in \mathcal{B}(\mathcal{H}_+)$). Moreover, for the rotated quantum Heisenberg antiferromagnet on the even periodic torus $\mathbb{T}_L^d$ (whose $\vartheta$-real spin components are $S_x^1$ and $S_x^3$, while $S_x^2$ is $\vartheta$-odd and enters with opposite sign), coupling a real scalar field $h : \mathbb{T}_L^d \to \mathbb{R}$ to a $\vartheta$-real component $S_x^a$ ($a \in \{1, 3\}$) via

$$
H(h) = H(0) + \frac{1}{2} \sum_{\{x, y\}} \big((S_x^a - S_y^a - (h_x - h_y))^2 - (S_x^a - S_y^a)^2\big)
$$

yields *Gaussian domination* across all bond-bisecting reflection planes:

$$
\operatorname{tr}\big(e^{-\beta H(h)}\big) \le \operatorname{tr}\big(e^{-\beta H(0)}\big)
\qquad \text{for every } h : \mathbb{T}_L^d \to \mathbb{R}.
$$

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): quantum Heisenberg and Hubbard lattice Hamiltonians on a periodic torus

## Proof depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): bipartite decomposition of the finite-torus quantum Heisenberg Hamiltonian

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, Theorem 2.2 and Theorem 3.1, [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
- J. Fröhlich, R. Israel, E. H. Lieb, and B. Simon, "Phase transitions and reflection positivity. I. General theory and long range lattice models", *Communications in Mathematical Physics* 62 (1978), 1–34, Theorem 2.1, [doi:10.1007/BF01940327](https://doi.org/10.1007/BF01940327).
