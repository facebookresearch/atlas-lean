# Kipnis–Shamir invariant-subspace attack on balanced Oil-and-Vinegar

For balanced Oil-and-Vinegar ($v = o$) over a finite field $\mathbb{F}_q$ with invertible polar matrix $M_a$, the oil subspace $\mathcal{O}$ is an invariant subspace of $M_a^{-1} M_b$, enabling polynomial-time key recovery, whereas unbalanced parameters $v \ge 2o$ defeat this invariance.

Let $\mathbb{F}_q$ be a finite field, $v, o \ge 1$, $n = v + o$, and let $\mathcal{P} = (p_1, \dots, p_o)$ be a homogeneous Oil-and-Vinegar public key with oil subspace $\mathcal{O} \subset \mathbb{F}_q^n$ of dimension $o$ and polar differential matrices $M_1, \dots, M_o \in \mathbb{F}_q^{n \times n}$.

**Theorem (Kipnis–Shamir, 1998; Kipnis–Patarin–Goubin, 1999).**

1. **Balanced invariance ($v = o$).** Suppose $v = o$ (so $n = 2o$) and $M_a = \sum_{k=1}^o \alpha_k M_k$ is invertible (in any characteristic, including $\mathrm{char}(\mathbb{F}_q) = 2$, the secret block form $G_a = \begin{pmatrix} B_a & C_a \\ C_a^{\mathsf T} & 0 \end{pmatrix}$ satisfies $\det(G_a) = (-1)^o \det(C_a)^2$, so $M_a$ is invertible iff the $o \times o$ cross-term block $C_a$ is nonsingular). Then for every linear combination $M_b = \sum_{k=1}^o \beta_k M_k$, the operator $W_{a, b} = M_a^{-1} M_b \in \mathbb{F}_q^{2o \times 2o}$ leaves $\mathcal{O}$ invariant:

$$
M_a^{-1} M_b(\mathcal{O}) \subseteq \mathcal{O}.
$$

Consequently, $\mathcal{O}$ is a common $o$-dimensional invariant subspace of the operators $\{M_a^{-1} M_k\}_{k=1}^o$. By factoring characteristic polynomials and extracting invariant subspaces of random combinations $M_a^{-1} M_b$ over $\mathbb{F}_q$ and testing the vanishing condition $u^{\mathsf T} M_k w = 0$, the oil subspace $\mathcal{O}$ (and hence an equivalent signing key) is recovered in expected polynomial time in $o$ and $\log q$.

2. **Obstruction for unbalanced parameters ($v > o$, and in particular $v \ge 2o$).** When $v > o$, every polar matrix maps the $o$-dimensional subspace $\mathcal{O}$ into the strictly larger $v$-dimensional space $\mathcal{O}^{\perp}$, so $M_a(\mathcal{O})$ is only a proper $o$-dimensional subspace of $\mathcal{O}^{\perp}$. Thus $M_b(\mathcal{O}) \subseteq \mathcal{O}^{\perp}$ need not lie in $M_a(\mathcal{O})$, and for generic invertible $M_a$ we have $M_a^{-1} M_b(\mathcal{O}) \not\subseteq \mathcal{O}$. The Kipnis–Patarin–Goubin extension to unbalanced parameters has complexity $O(q^{v - o - 1} o^4)$, which is at least $\Omega(q^{o - 1} o^4)$ whenever $v \ge 2o$.

## Proof sketch

When $v = o$ and $M_a$ is invertible, the vanishing of $M_a$ on $\mathcal{O} \times \mathcal{O}$ yields $M_a(\mathcal{O}) \subseteq \mathcal{O}^{\perp}$; since $\dim(M_a(\mathcal{O})) = o = 2o - o = \dim(\mathcal{O}^{\perp})$, we obtain the exact equality $M_a(\mathcal{O}) = \mathcal{O}^{\perp}$. For any $M_b$, the same vanishing gives $M_b(\mathcal{O}) \subseteq \mathcal{O}^{\perp} = M_a(\mathcal{O})$. Multiplying on the left by $M_a^{-1}$ yields $M_a^{-1} M_b(\mathcal{O}) \subseteq \mathcal{O}$. In the secret $(V, O)$ basis where $G_a = \begin{pmatrix} B_a & C_a \\ C_a^{\mathsf T} & 0 \end{pmatrix}$, we have $\det(G_a) = (-1)^o \det(C_a)^2$, and $G_a^{-1} G_b$ is block lower-triangular with diagonal blocks $(C_b C_a^{-1})^{\mathsf T}$ (on $V$) and $C_a^{-1} C_b$ (on $O$), which are similar matrices. Hence the characteristic polynomial of $M_a^{-1} M_b$ is a square, and its invariant-subspace decomposition isolates $\mathcal{O}$ in polynomial time. When $v > o$, $\dim(\mathcal{O}^{\perp}) = v > o = \dim(M_a(\mathcal{O}))$, breaking $M_b(\mathcal{O}) \subseteq M_a(\mathcal{O})$.

## Depends on

- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [UOV signing reduces to solving a linear system](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/uov-signing-linearization.md)
- [Eigenvalues are the roots of the characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Proof depends on

- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Eigenvalues are the roots of the characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- A. Kipnis and A. Shamir, "Cryptanalysis of the Oil and Vinegar Signature Scheme", *CRYPTO 1998*, LNCS 1462, Springer, 1998, Sections 3–4 ([DOI 10.1007/BFb0055733](https://doi.org/10.1007/BFb0055733)).
- A. Kipnis, J. Patarin, and L. Goubin, "Unbalanced Oil and Vinegar Signature Schemes", *EUROCRYPT 1999*, LNCS 1592, Springer, 1999, Sections 3–4 ([DOI 10.1007/3-540-48910-X_15](https://doi.org/10.1007/3-540-48910-X_15)).
