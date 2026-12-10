# Reconciliation attack on Unbalanced Oil and Vinegar

Recovering a single nonzero oil vector $x_1 \in \mathcal{O}$ of a UOV public map $\mathcal{P} : \mathbb{F}_q^{v+o} \to \mathbb{F}_q^o$ reduces to solving a quadratic system of $o$ equations in $v$ variables via a codimension-$o$ affine slice, after which linear polar equations recover the remaining oil basis.

Let $\mathcal{P} = (p_1, \dots, p_o) : \mathbb{F}_q^n \to \mathbb{F}_q^o$ ($n = v + o$) be a homogeneous UOV public key with secret $o$-dimensional oil subspace $\mathcal{O} \subset \mathbb{F}_q^n$ and polar differential matrices $M_1, \dots, M_o \in \mathbb{F}_q^{n \times n}$.

**Theorem (Ding–Yang–Chen–Chen–Cheng, 2008; Beullens, 2021).**

1. **Reconciliation reduction to $v$-variable $\mathrm{MQ}$:** Because $\dim(\mathcal{O}) = o$, fixing a generic affine subspace $A \subset \mathbb{F}_q^n$ of codimension $o$ (equivalently fixing $o - 1$ coordinates of $x \in \mathbb{F}_q^n$ to $0$ and one coordinate to $1$, leaving $n - o = v$ free variables) intersects $\mathcal{O}$ in a unique nonzero point with probability $1 - O(q^{-1})$. Restricting $\mathcal{P}(x) = 0$ to $A$ yields an $\mathrm{MQ}$ system of $o$ quadratic equations in $v$ variables whose solution $x_1 \in \mathcal{O} \setminus \{0\}$ is a secret oil vector.
2. **Iterative basis recovery:** Once $j \ge 1$ linearly independent vectors $x_1, \dots, x_j \in \mathcal{O}$ have been recovered, every remaining vector $x \in \mathcal{O}$ satisfies the $j o$ linear polar equations

$$
x_s^{\mathsf T} M_k x = 0 \qquad (1 \le s \le j,\ 1 \le k \le o).
$$

Substituting these linear constraints drops the remaining search dimension by up to $o$ per recovered vector, so once $\lceil v / o \rceil$ independent oil vectors are known, linear algebra alone generically recovers a basis of the entire oil subspace $\mathcal{O}$.

## Proof sketch

In the standard UOV basis $\mathcal{O} = \operatorname{col}\binom{\mathbf{O}}{I_o}$, the last $o$ coordinates of an oil vector can be prescribed freely. Setting the last $o$ coordinates of $x \in \mathbb{F}_q^n$ to $(1, 0, \dots, 0)^{\mathsf T}$ defines an affine subspace $A$ of codimension $o$ (dimension $v$) that meets $\mathcal{O}$ in the unique vector $x_1 = (\mathbf{O}_{*, 1}, 1, 0, \dots, 0)^{\mathsf T}$ with $v$ unknown entries satisfying $p_k(x_1) = 0$ ($1 \le k \le o$). Once $x_1, \dots, x_j \in \mathcal{O}$ are found, polar vanishing $x_s^{\mathsf T} M_k x = 0$ imposes $j o$ homogeneous linear constraints on $\mathcal{O}$; when the coefficient matrix has rank at least $v$, its kernel equals $\mathcal{O}$ directly.

## Depends on

- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [Multivariate Quadratic (MQ) problem over a finite field](multivariate-quadratic-problem.md)

## Proof depends on

- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- J. Ding, B.-Y. Yang, C.-H. O. Chen, M.-S. Chen, and C.-M. Cheng, "New Differential-Algebraic Attacks and Reparametrization of Rainbow", *ACNS 2008*, LNCS 5037, Springer, 2008, Section 3 ([DOI 10.1007/978-3-540-68914-0_15](https://doi.org/10.1007/978-3-540-68914-0_15)).
- W. Beullens, "Improved Cryptanalysis of UOV and Rainbow", *EUROCRYPT 2021*, LNCS 12696, Springer, 2021, Section 3 ([DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)).
