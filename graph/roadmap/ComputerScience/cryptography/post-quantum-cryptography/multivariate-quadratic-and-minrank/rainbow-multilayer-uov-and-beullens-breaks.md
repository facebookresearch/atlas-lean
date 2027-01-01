# Multilayer Rainbow signatures and Beullens's key-recovery attacks

Multilayer Rainbow nests a chain of oil subspaces $\mathcal{O}_2 \subset \mathcal{O}_1 \subset \mathbb{F}_q^n$ to reduce UOV key size, but the two-layer structure exposes rectangular MinRank and simple-attack key recoveries that break NIST Rainbow Level I parameters below their target security.

Let $\mathbb{F}_q$ be a finite field and choose layer sizes $v_1, o_1, o_2 \ge 1$ with $n = v_1 + o_1 + o_2$ and $m = o_1 + o_2$. A homogeneous two-layer *Rainbow* public map $\mathcal{P} = S \circ \mathcal{F} \circ T : \mathbb{F}_q^n \to \mathbb{F}_q^m$ composes invertible **linear** maps $S \in \mathrm{GL}_m(\mathbb{F}_q)$ and $T \in \mathrm{GL}_n(\mathbb{F}_q)$ with a central map $\mathcal{F}$ whose first $o_1$ homogeneous quadratic polynomials are Oil-and-Vinegar in $(v_1, o_1)$ variables (independent of the last $o_2$ variables) and whose last $o_2$ polynomials are Oil-and-Vinegar in $(v_1 + o_1, o_2)$ variables. This induces a flag of secret subspaces $\mathcal{O}_2 \subset \mathcal{O}_1 \subset \mathbb{F}_q^n$ with $\dim(\mathcal{O}_2) = o_2$, $\dim(\mathcal{O}_1) = o_1 + o_2$, and an $o_2$-dimensional subspace $W \subset \mathbb{F}_q^m$ such that $\mathcal{P}(\mathcal{O}_2) = \{0\}$ and $\mathcal{P}(\mathcal{O}_1) \subseteq W$.

**Theorem (Beullens, 2021; Beullens, 2022).** The nested flag $(\mathcal{O}_2 \subset \mathcal{O}_1, W)$ enables structural key-recovery attacks strictly faster than generic UOV attacks on parameters of the same $(n, m)$:

1. **Rectangular MinRank attack (Beullens, 2021):** For every $x \in \mathcal{O}_2$, the differential map $\mathcal{P}'(x, \cdot) : \mathbb{F}_q^n \to \mathbb{F}_q^m$ maps all of $\mathbb{F}_q^n$ into the $o_2$-dimensional subspace $W$ (since the first $o_1$ central polynomials do not involve the last $o_2$ variables at all), so $\operatorname{rank}(\mathcal{P}'(x, \cdot)) \le o_2$. Searching for a nonzero $x \in \mathbb{F}_q^n$ whose $m \times n$ differential matrix $\mathcal{P}'(x, \cdot)$ has rank at most $o_2$ is a rectangular $\mathrm{MinRank}(q, m, n, n, o_2)$ instance solvable via Support-Minors.
2. **Simple attack (Beullens, 2022):** Sampling a random $x \in \mathbb{F}_q^n$, define the linear map $D_x(y) = \mathcal{P}'(x, y)$. Because $D_x(\mathcal{O}_2) \subseteq W$ and $\dim(\mathcal{O}_2) = \dim(W) = o_2$, the restriction $D_x|_{\mathcal{O}_2} : \mathcal{O}_2 \to W$ has a nontrivial kernel with probability approximately $1/q$ over random $x$. Whenever $\ker(D_x) \cap \mathcal{O}_2 \neq \{0\}$, solving the quadratic system $\{\mathcal{P}(y) = 0,\ D_x(y) = 0\}$ (which has only $n - m = v_1$ free variables after eliminating $D_x(y) = 0$) recovers a nonzero vector $y \in \mathcal{O}_2$ after about $q$ trials. Using the simple attack, Beullens (2022) recovered a secret key for the NIST Round-2 Rainbow Level I parameters ($q = 16, v_1 = 32, o_1 = 32, o_2 = 32$) in roughly $53$ hours on a single laptop; combined with the 2021 attacks, these breaks fall below the claimed security levels for the NIST Round-3 Rainbow parameter sets as well.

## Depends on

- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Two-layer Rainbow public map and its secret subspace flag](rainbow-two-layer-central-map.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [The MinRank problem over a finite field](minrank-problem.md)
- [Support-Minors algebraic modeling of MinRank](support-minors-minrank-modeling.md)
- [Reconciliation attack on Unbalanced Oil and Vinegar](reconciliation-attack-on-uov.md)
- [Beullens's intersection attack on UOV](intersection-attack-on-uov.md)

## Proof depends on

- [Two-layer Rainbow public map and its secret subspace flag](rainbow-two-layer-central-map.md)
- [Rectangular MinRank attack on two-layer Rainbow](rainbow-rectangular-minrank-attack.md)
- [Beullens's simple attack on two-layer Rainbow](rainbow-simple-attack.md)
- [Recovering an equivalent Rainbow key from the second oil subspace](rainbow-key-recovery-from-the-second-oil-subspace.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [Support-Minors algebraic modeling of MinRank](support-minors-minrank-modeling.md)
- [Reconciliation attack on Unbalanced Oil and Vinegar](reconciliation-attack-on-uov.md)
- [Beullens's intersection attack on UOV](intersection-attack-on-uov.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Expansion

A good expansion starts by finding the sections of Beullens (2021), cited below as Section 4, that describe Rainbow and the rectangular MinRank attack, and
corrects that locator. The four parts of the theorem have pages of their own, listed under Proof depends on.

## Sources

- J. Ding and D. Schmidt, "Rainbow, a New Multivariable Polynomial Signature Scheme", *ACNS 2005*, LNCS 3531, Springer, 2005, Section 2 ([DOI 10.1007/11496137_12](https://doi.org/10.1007/11496137_12)).
- W. Beullens, "Improved Cryptanalysis of UOV and Rainbow", *EUROCRYPT 2021*, LNCS 12696, Springer, 2021, Section 4 ([DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)).
- W. Beullens, "Breaking Rainbow Takes a Weekend on a Laptop", *CRYPTO 2022*, LNCS 13508, Springer, 2022, Sections 3–5 ([DOI 10.1007/978-3-031-15979-4_16](https://doi.org/10.1007/978-3-031-15979-4_16)).
