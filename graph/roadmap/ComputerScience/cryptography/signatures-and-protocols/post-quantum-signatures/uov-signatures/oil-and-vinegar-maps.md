# Oil-and-vinegar quadratic maps and the UOV trapdoor

Let $\mathbb{F}$ be a finite field and $n = v + o$ with $v$ *vinegar* and $o$ *oil* variables. A homogeneous *oil-and-vinegar* quadratic polynomial in $x = (x_V, x_O)$ is one with no oil–oil monomials, $f(x) = \sum_{i, j \le v} \alpha_{ij} x_i x_j + \sum_{i \le v < j} \beta_{ij} x_i x_j$. The UOV *central map* is $\mathcal{F} = (f_1, \dots, f_o)$ with independent such polynomials, and the *public map* is $\mathcal{P} = \mathcal{F} \circ T$ for a uniform invertible linear map $T$ of $\mathbb{F}^n$. Its *secret subspace* is $\mathcal{O} = T^{-1}(\{x_V = 0\})$. In UOV version 3.0 the oil subspace is the column space of $\binom{\mathbf{O}}{I_o}$ for $\mathbf{O} \in \mathbb{F}^{v \times o}$, and each public polynomial is given by an upper-triangular block matrix $\begin{pmatrix} P^{(1)} & P^{(2)} \\ 0 & P^{(3)} \end{pmatrix}$. The fields are $\mathbb{F}_{16} = \mathbb{F}_2[X]/(X^4 + X + 1)$ and $\mathbb{F}_{256} = \mathbb{F}_2[X]/(X^8 + X^4 + X^3 + X + 1)$.

## Remarks

The source's claims beyond the statement above. Beullens and coauthors generate the public key as "a sequence of multivariate quadratic polynomials $p_1, \dots, p_m$ that vanish on the oil space $\mathcal{O}$ determined by $\mathbf{O}$", and write: "Here, $\mathrm{Upper}(M)$ denotes the unique upper-triangular matrix $M'$ such that the difference $M' - M$ is alternating" (Section 3.1, "About the public key", p. 12). These are [The UOV public map vanishes on its secret subspace](../public-map-eq-zero-and-finrank-secret-su.md) and [Uniqueness of the UOV 3.0 matrix $P^{(3)}$](../exists-unique-block-triangular-eq-zero-o.md).

See also [Oil-and-vinegar polynomials vanish on the oil subspace](../eval-eq-zero-of-mem-oil-subspace.md).

## Sources

- Ward Beullens et al., "UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation", Version 3.0, 2026.
