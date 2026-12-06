# The mark homomorphism of finite group actions

For a finite group $G$, let $A(G)$ denote the Grothendieck ring of finite
left $G$-sets, with disjoint union and Cartesian product. Write $C(G)$ for
the ring of integer-valued functions on conjugacy classes of subgroups of
$G$, with pointwise operations. The mark homomorphism is the unital ring map

$$
m_G:A(G)\longrightarrow C(G),\qquad m_G([X])([H])=|X^H|.
$$

## Proof sketch

Translation by $g$ bijects $X^H$ with $X^{gHg^{-1}}$. Taking fixed points
commutes with finite disjoint unions and Cartesian products for the diagonal
action; the one-point trivial action has every mark equal to $1$. These
identities give the ring map on group completion.

## Depends on

- [Action of a monoid or a group on a set](../../group-actions/group-action.md)
- [Conjugate subgroups](../../../conjugacy-classes/conjugation-and-the-class-equation/conjugate-subgroups.md)

## Sources

- Stefan Schwede, *Lectures on Equivariant Stable Homotopy Theory*, 19 October 2026 — [checked edition](https://www.math.uni-bonn.de/~schwede/equivariant.pdf), §6: the Burnside ring, p. 66; the fixed-point counting map immediately before Proposition 6.17, p. 68.
