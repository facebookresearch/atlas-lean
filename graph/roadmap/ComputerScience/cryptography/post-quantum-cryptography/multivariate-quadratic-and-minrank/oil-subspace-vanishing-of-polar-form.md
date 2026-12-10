# Vanishing of Oil-and-Vinegar polar matrices on the oil subspace

For any Oil-and-Vinegar quadratic map $\mathcal{P} = \mathcal{F} \circ T : \mathbb{F}_q^{v+o} \to \mathbb{F}_q^o$, every public polar differential matrix $M_k$ vanishes identically on the $o$-dimensional oil subspace $\mathcal{O} \times \mathcal{O}$, so $M_k(\mathcal{O}) \subseteq \mathcal{O}^{\perp}$.

Let $\mathbb{F}_q$ be any finite field (of odd or even characteristic), let $v, o \ge 1$, set $n = v + o$, and let $\mathcal{P} = (p_1, \dots, p_o) = \mathcal{F} \circ T : \mathbb{F}_q^n \to \mathbb{F}_q^o$ be a homogeneous Oil-and-Vinegar quadratic map with central map $\mathcal{F} = (f_1, \dots, f_o)$, secret invertible linear transformation $T \in \mathrm{GL}_n(\mathbb{F}_q)$, and $o$-dimensional oil subspace $\mathcal{O} = T^{-1}(\{0\}^v \times \mathbb{F}_q^o) \subset \mathbb{F}_q^n$.

**Theorem.** Let $M_k \in \mathbb{F}_q^{n \times n}$ ($1 \le k \le o$) be the polar differential matrix of the public component $p_k$. Then:

1. In the secret coordinates $(x_V, x_O) = T(x)$, each central polar matrix $G_k = (T^{-1})^{\mathsf T} M_k T^{-1}$ has block form

$$
G_k = \begin{pmatrix} B_k & C_k \\ C_k^{\mathsf T} & 0_{o \times o} \end{pmatrix},
$$

where $B_k \in \mathbb{F}_q^{v \times v}$ is symmetric and the bottom-right $o \times o$ block is identically zero.
2. Consequently, for every $k \in \{1, \dots, o\}$ and all $u, w \in \mathcal{O}$,

$$
p_k'(u, w) = u^{\mathsf T} M_k w = 0.
$$

3. Equivalently, $\mathcal{O}$ is a common totally isotropic subspace for all $M_1, \dots, M_o$, and every $M_k$ maps $\mathcal{O}$ into the $v$-dimensional Euclidean orthogonal complement $\mathcal{O}^{\perp} = \{y \in \mathbb{F}_q^n : u^{\mathsf T} y = 0 \text{ for all } u \in \mathcal{O}\}$. In particular, when $v = o$ and $M_k$ is invertible, $M_k(\mathcal{O}) = \mathcal{O}^{\perp}$ has exact dimension $o = v$.

## Proof sketch

Because each central polynomial $f_k(x_V, x_O)$ contains no quadratic oil-oil monomials $x_i x_j$ ($i, j > v$), $f_k$ vanishes identically on $V_O = \{0\}^v \times \mathbb{F}_q^o$. Hence for any $u, w \in \mathcal{O}$ we have $T u, T w \in V_O$ and $T(u + w) = T u + T w \in V_O$, so $p_k'(u, w) = f_k(Tu + Tw) - f_k(Tu) - f_k(Tw) = 0$. In block coordinates this says the bottom-right $o \times o$ block of $G_k = (T^{-1})^{\mathsf T} M_k T^{-1}$ is zero. Thus $u^{\mathsf T} (M_k w) = 0$ for all $u, w \in \mathcal{O}$, which means $M_k(\mathcal{O}) \subseteq \mathcal{O}^{\perp}$. Since $\dim(\mathcal{O}) = o$, rank-nullity yields $\dim(\mathcal{O}^{\perp}) = n - o = v$; if $M_k$ is invertible and $v = o$, then $\dim(M_k(\mathcal{O})) = o = \dim(\mathcal{O}^{\perp})$, forcing equality $M_k(\mathcal{O}) = \mathcal{O}^{\perp}$.

## Depends on

- [Polar differential matrix of a quadratic map](polar-differential-matrix-of-quadratic-map.md)
- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Proof depends on

- [Polar differential matrix of a quadratic map](polar-differential-matrix-of-quadratic-map.md)
- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- A. Kipnis and A. Shamir, "Cryptanalysis of the Oil and Vinegar Signature Scheme", *CRYPTO 1998*, LNCS 1462, Springer, 1998, Section 2 ([DOI 10.1007/BFb0055733](https://doi.org/10.1007/BFb0055733)).
- A. Kipnis, J. Patarin, and L. Goubin, "Unbalanced Oil and Vinegar Signature Schemes", *EUROCRYPT 1999*, LNCS 1592, Springer, 1999, Section 3 ([DOI 10.1007/3-540-48910-X_15](https://doi.org/10.1007/3-540-48910-X_15)).
