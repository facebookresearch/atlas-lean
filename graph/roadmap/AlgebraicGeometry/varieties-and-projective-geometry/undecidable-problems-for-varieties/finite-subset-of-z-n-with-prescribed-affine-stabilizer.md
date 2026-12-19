# A finite subset of ℤ^n whose affine stabilizer is a prescribed group

For each $n \ge 3$ there is a finite subset of $\mathbb{Z}^n$ containing $\vec 0$ whose stabilizer among affine automorphisms of $\mathbb{Z}^n$ is the group of linear maps fixing the first $n-1$ standard basis vectors and sending the last one to a vector with last coordinate $\pm1$.

The group of affine linear automorphisms of $\mathbb{Z}^n$ is the semidirect product $\mathrm{GL}_n(\mathbb{Z}) \ltimes \mathbb{Z}^n$, with $(A, \vec b)$ acting as $\vec x \mapsto A\vec x + \vec b$. For each $n \ge 3$ there is a finite subset $S \subseteq \mathbb{Z}^n$ containing $\vec 0 = (0, \dots, 0)$ such that the subgroup of $\mathrm{GL}_n(\mathbb{Z}) \ltimes \mathbb{Z}^n$ mapping $S$ to $S$ is the group $G$ of linear maps whose matrices have the first $n-1$ standard basis vectors as their first $n-1$ columns and last column $(a_1, \dots, a_n)$, with $a_1, \dots, a_n \in \mathbb{Z}$ and $a_n = \pm1$.

## Proof sketch

Let $p_i$ be the $i$-th prime, $v_i$ the vector with $p_i$ in the $i$-th coordinate and $0$ elsewhere ($1 \le i \le n-1$), and $S = \{\vec 0, v_1, \dots, v_{n-1}\}$. Each $v_i-v_j$ for $i\ne j$ is primitive because its nonzero coordinates are distinct primes. No difference from $\vec 0$ to another point is primitive. Since $n\ge3$, at least two $v_i$ are present, so preservation of primitive differences forces the map to fix $\vec 0$. It is then linear and fixes each $v_i$, the only nonzero vector of $S$ divisible by $p_i$. So it fixes $S$ pointwise and acts trivially on its affine span, hence on $\mathbb{Z}^{n-1} \times 0$; so it lies in $G$. Conversely, elements of $G$ map $S$ to $S$.

## Depends on

- [Group](../../../GroupTheory/group-basics/group.md), for the affine action and its stabilizer

## Proof depends on

None.

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Lemma 2.1 with its proof.
