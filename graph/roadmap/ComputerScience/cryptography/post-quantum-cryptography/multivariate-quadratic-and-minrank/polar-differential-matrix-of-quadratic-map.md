# Polar differential matrix of a quadratic map

For a quadratic polynomial $p : \mathbb{F}_q^n \to \mathbb{F}_q$ represented by a matrix $A \in \mathbb{F}_q^{n \times n}$ as $p(x) = x^{\mathsf T} A x + b^{\mathsf T} x + c$, its polar bilinear form $p'(x, y) = p(x + y) - p(x) - p(y) + p(0)$ has symmetric Gram matrix $M = A + A^{\mathsf T}$.

Let $\mathbb{F}_q$ be a finite field and let $\mathcal{P} = (p_1, \dots, p_m) : \mathbb{F}_q^n \to \mathbb{F}_q^m$ be a quadratic map with components $p_k(x) = x^{\mathsf T} A_k x + b_k^{\mathsf T} x + c_k$ for upper-triangular matrices $A_k \in \mathbb{F}_q^{n \times n}$.

For each $k \in \{1, \dots, m\}$, we define the *polar form* (also called the *discrete differential*) of $p_k$ as the symmetric bilinear form $p_k' : \mathbb{F}_q^n \times \mathbb{F}_q^n \to \mathbb{F}_q$ given by

$$
p_k'(x, y) = p_k(x + y) - p_k(x) - p_k(y) + p_k(0) = x^{\mathsf T} (A_k + A_k^{\mathsf T}) y.
$$

We call the symmetric matrix $M_k = A_k + A_k^{\mathsf T} \in \mathbb{F}_q^{n \times n}$ the *polar differential matrix* of $p_k$.

- When $\mathrm{char}(\mathbb{F}_q) \neq 2$, $M_k$ determines the homogeneous quadratic part of $p_k$ uniquely via $x^{\mathsf T} A_k x = \tfrac{1}{2} x^{\mathsf T} M_k x$.
- When $\mathrm{char}(\mathbb{F}_q) = 2$, $M_k = A_k + A_k^{\mathsf T}$ is alternating (symmetric with zero diagonal), so its rank is always even and $M_k$ loses the diagonal square terms $a_{ii}^{(k)} x_i^2$ while retaining all cross terms $a_{ij}^{(k)} (x_i y_j + x_j y_i)$ ($i < j$).

Under any invertible linear change of coordinates $x = T u$ ($T \in \mathrm{GL}_n(\mathbb{F}_q)$), the polar matrix transforms by congruence: $M_{p_k \circ T} = T^{\mathsf T} M_k T$.

## Depends on

- [Multivariate Quadratic (MQ) problem over a finite field](multivariate-quadratic-problem.md)
- [Rank of a bilinear form via its Gram matrix](../../../../LinearAlgebra/bilinear-and-quadratic-forms/rank-of-a-bilinear-form/bilin-form-rank-eq-matrix-rank.md)

## Proof depends on

None.

## Sources

- A. Kipnis and A. Shamir, "Cryptanalysis of the Oil and Vinegar Signature Scheme", *CRYPTO 1998*, LNCS 1462, Springer, 1998, Section 2 ([DOI 10.1007/BFb0055733](https://doi.org/10.1007/BFb0055733)).
- W. Beullens, "Improved Cryptanalysis of UOV and Rainbow", *EUROCRYPT 2021*, LNCS 12696, Springer, 2021, Section 2 ([DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)).
