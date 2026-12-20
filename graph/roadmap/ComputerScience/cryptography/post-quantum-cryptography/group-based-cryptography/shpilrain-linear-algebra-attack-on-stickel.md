# Shpilrain's linear-algebra attack on Stickel's protocol

Shpilrain (2008) shows that Stickel's choice of platform "makes the scheme vulnerable to linear algebra attacks with very high success rate in recovering the shared secret key (100% in our experiments)": a solution $(x, y)$ of a linear system for matrices commuting with $a$ and $b$ such that $x w = u y$, with $y$ invertible, gives the shared key without solving discrete logarithms.

Consider an execution of Stickel's key-exchange protocol over $M_d(\mathbb{F}_q)$ with public invertible matrices $a, b, w \in \mathrm{GL}_d(\mathbb{F}_q)$ and transcript $u = a^r w b^s$, $v = a^{r'} w b^{s'}$.

**Theorem (Shpilrain, 2008).** Consider the system of homogeneous linear equations over $\mathbb{F}_q$ in the $2 d^2$ scalar entries of the unknown matrices $(x, y) \in M_d(\mathbb{F}_q) \times M_d(\mathbb{F}_q)$:

$$
x a = a x, \qquad y b = b y, \qquad x w = u y.
$$

1. This linear system is consistent because $(x, y) = (a^r, b^{-s})$ is a solution with $y$ invertible.
2. For **any** solution $(x, y) \in M_d(\mathbb{F}_q)^2$ with $y \in \mathrm{GL}_d(\mathbb{F}_q)$, the matrix $x v y^{-1}$ equals the exact shared secret $K = a^{r + r'} w b^{s + s'}$:

$$
x v y^{-1} = x (a^{r'} w b^{s'}) y^{-1} = a^{r'} (x w) y^{-1} b^{s'} = a^{r'} u b^{s'} = K.
$$

## Depends on

- [Stickel's non-abelian matrix-group key-exchange protocol](stickel-matrix-group-key-exchange.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Proof depends on

- [Stickel's non-abelian matrix-group key-exchange protocol](stickel-matrix-group-key-exchange.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- V. Shpilrain, "Cryptanalysis of Stickel's Key Exchange Scheme", *Computer Science – Theory and Applications (CSR 2008)*, LNCS 5010, Springer, 2008, Sections 3–4 ([DOI 10.1007/978-3-540-79709-8_29](https://doi.org/10.1007/978-3-540-79709-8_29)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Section 4.4.1 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
