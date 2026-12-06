# Integral marks of the symmetric group on three letters

Let $G=S_3$, and order the subgroup conjugacy classes by
$1,\langle(12)\rangle,A_3,S_3$. The mark homomorphism, with rows the fixed
subgroups in that order and columns the corresponding transitive orbits,
has matrix

$$
\begin{pmatrix}
  6&3&2&1\\
  0&1&0&1\\
  0&0&2&1\\
  0&0&0&1
\end{pmatrix}.
$$

Its image consists of the integer tuples $(a,b,c,d)$ satisfying
$a\equiv b\pmod 2$, $a\equiv c\pmod 3$, and $c\equiv d\pmod 2$.
The image has index $12$ in $\mathbb Z^4$.

## Proof sketch

The trivial subgroup counts the entire orbit. The order-two subgroup
is self-normalizing and not contained in $A_3$; $A_3$ is normal of
index two. The final column is the one-point orbit. These facts give
every matrix entry. At the trivial subgroup the Weyl-element congruence
is $a+3b+2c\equiv0\pmod6$, using the three transpositions and two
three-cycles. At $A_3$ it is $c+d\equiv0\pmod2$. At the other two
subgroups the Weyl groups are trivial. These are equivalent to the
stated three congruences; the determinant gives index $12$.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Symmetric group](../../../automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group](../../symmetric-groups/alternating-group.md)
- [Cyclic subgroup](../../../group-basics/cyclic-subgroup.md)

## Proof depends on

- [The mark lattice and its index](finite-group-mark-lattice-index.md)
- [The congruences characterizing integral Burnside marks](finite-group-mark-image-congruences.md)
- [Order of the alternating group](../../symmetric-groups/order-of-alternating-group.md)
- [Index-two subgroups are normal](../../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md)

## Sources

- Stefan Schwede, *Lectures on Equivariant Stable Homotopy Theory*, 19 October 2026 — [checked edition](https://www.math.uni-bonn.de/~schwede/equivariant.pdf), Example 6.19, pp. 69–70; rows and columns are transposed here to use fixed subgroups as rows.
