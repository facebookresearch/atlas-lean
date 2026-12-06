# Curvature and torsion of connections in a tangent category

Let $(\mathcal X,\mathbb T)$ be a tangent category and $K$ a
[vertical connection](vertical-connection.md) on a differential bundle
$\mathsf q=(q:E\to M,+_q,0_q,\lambda)$.

**Curvature.** The *abstract curvature* of $K$ is

$$
D_K=\bigl\langle K\circ T(K)\circ c_E,\;K\circ T(K)\bigr\rangle:T^2E\longrightarrow E_2 ,
$$

and $K$ is *flat* if $D_K$ factors through the diagonal, that is, if
$K\circ T(K)\circ c_E=K\circ T(K)$. If the tangent category has negatives, the *curvature* of $K$
is the difference in the bundle $q$

$$
C_K=K\circ T(K)\circ c_E-K\circ T(K):T^2E\longrightarrow E ,
$$

so that $K$ is flat exactly when $C_K$ is the zero morphism. The *curvature tensor* takes
[vector fields](../tangent-structures/vector-fields-in-a-tangent-category.md)
$w_1,w_2$ on $M$ and a section $s$ of $q$ to the section

$$
R_K(w_1,w_2,s)=C_K\circ T^2(s)\circ T(w_1)\circ w_2:M\longrightarrow E .
$$

**Torsion.** Let $K:T^2M\to TM$ be affine. Its *abstract torsion* is

$$
W_K=\langle K\circ c_M,\;K\rangle:T^2M\longrightarrow T_2M ,
$$

and $K$ is *torsion-free* if $K\circ c_M=K$. If the tangent category has negatives, the *torsion*
of $K$ is $V_K=K\circ c_M-K:T^2M\to TM$, so that $K$ is torsion-free exactly when $V_K$ is the
zero morphism, and the *torsion tensor* of vector fields $w_1,w_2$ on $M$ is

$$
T_K(w_1,w_2)=V_K\circ T(w_1)\circ w_2:M\longrightarrow TM .
$$

## Depends on

- [Vertical connections](vertical-connection.md)
- [Vector fields and their bracket in a tangent category](../tangent-structures/vector-fields-in-a-tangent-category.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Connections in tangent categories*, Theory and
  Applications of Categories 32 (2017), no. 26, 835–888: Definition 3.17 (abstract curvature and
  flatness), Definition 3.20 (curvature), Definition 3.21 (the curvature tensor),
  Definition 3.24 (abstract torsion and torsion-freeness), Definition 3.29 (torsion) and
  Definition 3.30 (the torsion tensor).
  [TAC](http://www.tac.mta.ca/tac/volumes/32/26/32-26abs.html).
