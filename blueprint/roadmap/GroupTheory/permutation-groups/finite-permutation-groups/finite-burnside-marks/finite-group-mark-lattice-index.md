# The mark lattice and its index

For a finite group $G$ the mark homomorphism $m_G:A(G)\to C(G)$ is injective.
Its image has index

$$
[C(G):m_G(A(G))]=\prod_{[H]} |N_G(H)/H|,
$$

the product over subgroup conjugacy classes. With representatives
$H_1,\ldots,H_r$ in order of nondecreasing cardinality, the matrix with
row $i$ indexed by the fixed subgroup $H_i$ and column $j$ by the orbit
$G/H_j$ has entries

$$
M_{ij}=|\{gH_j: g^{-1}H_i g\leq H_j\}|.
$$

It is upper triangular with $M_{ii}=|N_G(H_i)/H_i|$.

## Proof sketch

Every finite $G$-set is a disjoint union of transitive orbits and the orbit
of a point with stabilizer $H$ is $G/H$. Thus these orbit classes give a
free abelian basis after group completion. For the left action on $G/H_j$,
$H_i$ fixes $gH_j$ exactly when $g^{-1}H_i g\leq H_j$. This cannot occur
when $i>j$: if the groups have equal orders then an inclusion would make
them conjugate, contradicting distinct representatives. For $i=j$ the
condition says exactly that $g\in N_G(H_i)$. The matrix therefore has
nonzero determinant equal to the product of its diagonal entries.
Its integral kernel is zero and the index of its image is the absolute
value of the determinant. Equivalently one may reduce the last coordinate
modulo its diagonal entry and then eliminate each higher remaining row
in reverse order, obtaining the product of the numbers of residues.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Normalizer of a subset of a group](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Subgroup index](../../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [The orbits of a group action partition the set acted on](../../group-actions/orbits-partition.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [The index of a subgroup of full rank as a determinant](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/orders-in-number-fields/det-to-matrix-ne-zero-and-nat-card-quoti.md)

## Sources

- Stefan Schwede, *Lectures on Equivariant Stable Homotopy Theory*, 19 October 2026 — [checked edition](https://www.math.uni-bonn.de/~schwede/equivariant.pdf), Proposition 6.17 and proof, pp. 68–69; the matrix here is transposed relative to the source’s orbit-row convention.
