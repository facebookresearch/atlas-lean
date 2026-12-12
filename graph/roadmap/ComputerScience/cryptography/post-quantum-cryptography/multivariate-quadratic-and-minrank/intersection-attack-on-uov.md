# Beullens's intersection attack on UOV

When $n < 3o$ (equivalently $v < 2o$), the intersection $M_1(\mathcal{O}) \cap M_2(\mathcal{O})$ (equivalently $\mathcal{O} \cap M_1^{-1} M_2(\mathcal{O})$) is guaranteed to be nontrivial, yielding a pair of oil vectors satisfying an overdetermined quadratic system in fewer variables than reconciliation.

Let $\mathcal{P} = (p_1, \dots, p_o) : \mathbb{F}_q^n \to \mathbb{F}_q^o$ ($n = v + o$) be a homogeneous UOV public key over $\mathbb{F}_q$ with secret $o$-dimensional oil subspace $\mathcal{O}$ and polar differential matrices $M_1, \dots, M_o \in \mathbb{F}_q^{n \times n}$. Let $k \ge 2$ be an integer such that $k \, o > (k - 1) v$ (for $k = 2$, this is the condition $v < 2o$, equivalently $n < 3o$). Assume $M_1, \dots, M_k$ are invertible linear combinations of the public polar matrices.

**Theorem (Beullens, 2021).** Define the subspaces $V_j = M_j(\mathcal{O}) \subseteq \mathcal{O}^{\perp}$ for $1 \le j \le k$. Since each $V_j$ has dimension $o$ inside the $v$-dimensional space $\mathcal{O}^{\perp}$, the intersection satisfies the dimension lower bound

$$
\dim\!\left(\bigcap_{j=1}^k M_j(\mathcal{O})\right) \ge k o - (k - 1) v > 0.
$$

Any nonzero vector $y \in \bigcap_{j=1}^k M_j(\mathcal{O})$ defines $k$ nonzero oil vectors $x_j = M_j^{-1} y \in \mathcal{O}$ ($1 \le j \le k$) linked by the linear relations $M_1 x_1 = M_2 x_2 = \dots = M_k x_k$. These vectors simultaneously satisfy all $\binom{k+1}{2} o$ quadratic equations

$$
p_\ell(x_j) = 0 \quad (1 \le j \le k) \qquad \text{and} \qquad p_\ell'(x_i, x_j) = 0 \quad (1 \le i < j \le k)
$$

for all $1 \le \ell \le o$, in $n - (k o - (k - 1) v) = k v - (k - 1) o$ effective unknowns after fixing the intersection degrees of freedom. For $k = 2$ and $v < 2o$, writing $\tilde{p}_1, \tilde{p}_2$ (with polar forms $\tilde{p}_1', \tilde{p}_2'$) for the linear combinations of $p_1, \dots, p_o$ whose polar matrices are $M_1, M_2$, the linear relation $M_1 x_1 = M_2 x_2$ forces the two polar equations $\tilde{p}_1'(x_1, x_2) = x_1^{\mathsf T} M_1 x_2 = x_2^{\mathsf T} M_2 x_2 = 2 \tilde{p}_2(x_2)$ and $\tilde{p}_2'(x_1, x_2) = x_1^{\mathsf T} M_2 x_2 = x_1^{\mathsf T} M_1 x_1 = 2 \tilde{p}_1(x_1)$ to be redundant (in odd characteristic, and similarly $\tilde{p}_1'(x_1, x_2) = \tilde{p}_2'(x_1, x_2) = 0$ identically from alternating symmetry in characteristic $2$), leaving $3o - 2$ quadratic equations in $2v - o$ variables.

## Proof sketch

Because each $M_j$ is invertible and maps $\mathcal{O}$ into $\mathcal{O}^{\perp}$, each $M_j(\mathcal{O})$ is an $o$-dimensional subspace of the $v$-dimensional vector space $\mathcal{O}^{\perp}$, hence has codimension $v - o$ inside $\mathcal{O}^{\perp}$. By subadditivity of codimension, the intersection of $k$ such subspaces has codimension at most $k(v - o)$ in $\mathcal{O}^{\perp}$, hence dimension at least $v - k(v - o) = k o - (k - 1) v > 0$. Taking $y \neq 0$ in this intersection gives $x_j = M_j^{-1} y \in \mathcal{O}$ for every $j$, equivalently $x_1 \in \mathcal{O} \cap M_1^{-1} M_2(\mathcal{O})$ for $k = 2$. Since $\mathcal{P}$ and $\mathcal{P}'$ vanish identically on $\mathcal{O}$, all $k o$ equations $p_\ell(x_j) = 0$ and $\binom{k}{2} o$ equations $p_\ell'(x_i, x_j) = 0$ hold, while $M_1 x_1 = M_j x_j$ expresses $x_2, \dots, x_k$ linearly in terms of $x_1$ and introduces the $2$ redundant identities for $k = 2$.

## Depends on

- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [Kipnis–Shamir invariant-subspace attack on balanced Oil-and-Vinegar](kipnis-shamir-attack-on-balanced-ov.md)
- [Reconciliation attack on Unbalanced Oil and Vinegar](reconciliation-attack-on-uov.md)
- [Gröbner-basis solving-degree complexity over finite fields](../groebner-basis-complexity/groebner-solving-degree-complexity.md)

## Proof depends on

- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- W. Beullens, "Improved Cryptanalysis of UOV and Rainbow", *EUROCRYPT 2021*, LNCS 12696, Springer, 2021, Section 3 ([DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)).
