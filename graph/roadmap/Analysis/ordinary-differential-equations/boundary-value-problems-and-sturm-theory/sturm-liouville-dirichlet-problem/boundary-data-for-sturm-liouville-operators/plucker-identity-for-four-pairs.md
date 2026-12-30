# Plücker identity for four pairs of boundary data

Let $R$ be a commutative ring, not necessarily with a multiplicative identity.
Take four arbitrary pairs $(u_i,v_i)\in R^2$, $1\le i\le 4$. Write
$D_{ij}=u_i v_j-v_i u_j$ for the determinant of columns $i$ and $j$, in that
order. Then

$$
D_{12}D_{34}+D_{13}D_{42}+D_{14}D_{23}=0.
$$

## Depends on

- [Commutative ring, not necessarily with an identity element](../../../../../Algebra/rings-and-fields/commutative-ring.md)

## Proof depends on

- [A relation among three pairs and their signed minors](three-pairs-and-their-signed-minors.md)

## Expansion

Apply the relation to columns $2,3,4$ in that order. Multiply its second coordinate by $u_1$ and subtract $v_1$ times its first coordinate. Check the middle coefficient $D_{42}$ rather than $D_{24}$. No minor needs to be invertible.

## Sources

- The determinant identity is derived here.
