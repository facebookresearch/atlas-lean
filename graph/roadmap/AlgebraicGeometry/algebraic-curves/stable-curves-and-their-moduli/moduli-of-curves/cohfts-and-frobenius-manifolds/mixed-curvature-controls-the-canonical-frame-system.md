# Mixed curvature controls the canonical frame system

Let $W\subset\mathbb C^N$, $N\ge2$, be open, with $u_a\ne u_b$ throughout $W$ for $a\ne b$. Let $\Gamma=(\gamma_{ab})$ be a holomorphic $N\times N$ matrix on $W$ with zero diagonal. Put $U=\operatorname{diag}(u_1,\ldots,u_N)$, let $E_i$ have its only nonzero entry $1$ at $(i,i)$, and set

$$
V=[\Gamma,U],\qquad V_i=[\Gamma,E_i],\qquad R_i=\partial_i V-[V_i,V].
$$

On holomorphic column vectors on $W\times\mathbb C^*$ consider the operators

$$
D_z=\partial_z-U-V/z,\qquad D_i=\partial_i-zE_i-V_i.
$$

Then $[D_z,D_i]$ acts by multiplication by $R_i/z$. Each $[D_i,D_j]$ acts by a matrix $C_{ij}$ independent of $z$ and with zero diagonal. If all $R_i$ vanish on $W$, then every $C_{ij}$ vanishes as well.

## Depends on

- Write $\partial_i=\partial/\partial u_i$ and $[A,B]=AB-BA$ for the [commutator bracket](../../../../../Algebra/nonassociative-algebras/nonunital-commutator-lie-algebras/of-non-unital-associative-ring.md).
- For a diagonal matrix $D$ with entries $d_a$, the $(a,b)$ entry of $[\Gamma,D]$ is $(d_b-d_a)\gamma_{ab}$.
- Operators multiply by composition. A matrix of functions acts by pointwise left multiplication.

## Proof depends on

- Coordinate derivatives of holomorphic functions commute and obey the product rule.
- The commutator of three operators satisfies $[D,[P,Q]]=[[D,P],Q]+[P,[D,Q]]$ by associativity.
- A complex matrix commuting with a diagonal matrix with pairwise distinct entries is diagonal (ATLAS, `Matrix.commute_diagonal_left_iff_of_injective`).

## Expansion

Check the sign convention for the connection against the source. In both commutators cancel the terms linear in $\Gamma$ without derivatives using the commuting diagonal matrices. For the diagonal of $[V_i,V_j]$, compare the two products term by term. When $R_i=0$ for every $i$, apply the commutator identity to $[D_z,[D_i,D_j]]$ and compare the constant and inverse powers of $z$.

## Sources

- B. Dubrovin, *Painlevé transcendents in two-dimensional topological field theory*, in *The Painlevé Property*, Springer, 1999, DOI 10.1007/978-1-4612-1532-5_6, for the canonical frame system. The computation here does not require symmetric coefficients.
