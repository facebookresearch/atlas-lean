# The lambda homomorphism of a skew left brace

Let $A$ have two group laws, written by juxtaposition and $\circ$, satisfying

$$
a\circ(bc)=(a\circ b)a^{-1}(a\circ c)
$$

for all $a,b,c\in A$, where the inverse is for the first law. Neither group is assumed
finite or abelian. For each $a\in A$, the map $\lambda_a(b)=a^{-1}(a\circ b)$ is an
automorphism of the first group. The map $a\mapsto\lambda_a$ is a group homomorphism
from $(A,\circ)$ to $\operatorname{Aut}(A,\cdot)$: for all $a,b,c\in A$,

$$
\lambda_{a\circ b}(c)=\lambda_a(\lambda_b(c)).
$$

## Depends on

- [Skew brace](../is-skew-brace.md), with the additive group written multiplicatively.
- [Automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Group homomorphism](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Group](../../../../GroupTheory/group-basics/group.md), for associativity and invertible left translations in both groups.
- [Undoing left multiplication](../../../../GroupTheory/group-basics/group-operations-and-identities/cancellation-with-inverses/undoing-left-multiplication.md)

## Sources

- [The lambda maps and the holomorph construction](README.md#the-lambda-maps-and-the-holomorph-construction)
