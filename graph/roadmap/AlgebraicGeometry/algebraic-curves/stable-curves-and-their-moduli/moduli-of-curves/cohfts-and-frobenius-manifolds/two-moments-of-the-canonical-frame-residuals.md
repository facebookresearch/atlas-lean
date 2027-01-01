# Two moments of the canonical frame residuals

Let $W\subset\mathbb C^N$, $N\ge2$, be open, with $u_a\ne u_b$ throughout $W$ for $a\ne b$. Let $\Gamma=(\gamma_{ab})$ be a holomorphic $N\times N$ matrix on $W$ with zero diagonal. Put $U=\operatorname{diag}(u_1,\ldots,u_N)$, let $E_i$ have its only nonzero entry $1$ at $(i,i)$, and set

$$
V=[\Gamma,U],\qquad V_i=[\Gamma,E_i],\qquad R_i=\partial_i V-[V_i,V].
$$

For $a\ne b$ put $r_i=(R_i)_{ab}/(u_b-u_a)$. Then

$$
r_c=\partial_c\gamma_{ab}-\gamma_{ac}\gamma_{cb}\quad(c\notin\{a,b\}),\qquad
\sum_i r_i=\sum_i\partial_i\gamma_{ab},\qquad
\sum_i u_i r_i=\gamma_{ab}+\sum_i u_i\partial_i\gamma_{ab}.
$$

Each $R_i$ has zero diagonal. For a fixed pair $a\ne b$, the entries $(R_i)_{ab}$ all vanish if and only if the displayed right sides all vanish, including when $N=2$.

## Depends on

- Write $\partial_i=\partial/\partial u_i$ and $[A,B]=AB-BA$ for the [commutator bracket](../../../../../Algebra/nonassociative-algebras/nonunital-commutator-lie-algebras/of-non-unital-associative-ring.md).
- For a diagonal matrix $D$ with entries $d_a$, the $(a,b)$ entry of $[\Gamma,D]$ is $(d_b-d_a)\gamma_{ab}$.
- Both sums run from $1$ through $N$. The two moments use the weights $1$ and $u_i$ respectively.

## Proof depends on

- The entry of a matrix product in row $a$, column $b$ is the sum of products through each intermediate index.
- Use $\partial_i u_j=\delta_{ij}$ and the product rule. The commutator is bilinear with $[V,V]=0$.
- The matrix with rows $(1,1)$ and $(u_a,u_b)$ is invertible because its determinant is $u_b-u_a\ne0$.

## Expansion

Check the order of the commutator against the source. Use $\sum_i V_i=0$ and $\sum_i u_iV_i=V$ before taking entries. Differentiate $V_{ab}=(u_b-u_a)\gamma_{ab}$, including the derivative of the coordinate difference. Once the entries away from $a,b$ vanish, the two moments are an invertible linear system in $r_a,r_b$.

## Sources

- B. Dubrovin, *Painlevé transcendents in two-dimensional topological field theory*, in *The Painlevé Property*, Springer, 1999, DOI 10.1007/978-1-4612-1532-5_6, for the canonical frame system. The computation here does not require symmetric coefficients.
