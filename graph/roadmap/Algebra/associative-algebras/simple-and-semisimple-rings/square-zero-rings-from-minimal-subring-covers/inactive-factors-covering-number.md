# Removing inactive field factors preserves the covering number

Let $R$ be a finite commutative ring with identity of prime characteristic, and let $J=J(R)$ satisfy $J^2=0$. Suppose $S$ is a subring containing $1_R$ and every element of $R$ is uniquely a sum of an element of $S$ and an element of $J$. Suppose $S=S_0\oplus F$ as a product of ring factors, where $F$ is a finite field, $S_0$ is a product of the other finite field factors (or the zero ring if there are none), and every element of $S_0$ annihilates $J$. Assume $J$ has dimension two over $F$ under multiplication in $R$. For a ring $A$, let $\sigma(A)$ be the least size of a finite cover by proper additive subgroups closed under multiplication, with no requirement that they contain $1_A$; set $\sigma(A)=\infty$ if there is no finite cover. If $R$ has a finite cover of size $\sigma(R)$ whose members all have the form $S+I=\{s+x:s\in S,\ x\in I\}$, with $I$ an ideal of $R$ maximal among the ideals strictly contained in $J$, then quotienting by the ideal $S_0$ of $R$ gives $\sigma(R/S_0)=\sigma(R)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Subrings not required to contain 1](../../../rings-and-fields/subring.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md)
- [Sum, intersection and product of two ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Proof depends on

- [Subring covers lift from a quotient](quotient-cover-lifting.md)

## Sources

- E. Swartz and N. J. Werner, Covering numbers of commutative rings, J. Pure Appl. Algebra 225 (2021), article 106622, doi:10.1016/j.jpaa.2020.106622; arXiv:2008.13218v1, quotient argument in the proof of Theorem 4.8(2), p. 10.
