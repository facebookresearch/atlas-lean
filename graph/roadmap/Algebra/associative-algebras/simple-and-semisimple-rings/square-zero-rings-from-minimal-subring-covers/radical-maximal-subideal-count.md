# Counting maximal proper subideals of the Jacobson radical

Let $R$ be a finite commutative ring with identity of prime characteristic, and let $J=J(R)$ satisfy $J^2=0$. Suppose $S$ is a subring containing $1_R$, every element of $R$ is uniquely a sum of an element of $S$ and an element of $J$, and $S$ is identified with a product $\prod_{i=1}^n F_i$ of finite fields with $n\geq 1$. For $1\leq i\leq n$, let $e_i$ be the identity in the $i$-th coordinate and zero elsewhere. Let $d_i$ be the dimension of $e_iJ=\{e_i x:x\in J\}$ as an $F_i$-vector space, with scalars acting by multiplication in $R$ through the $i$-th factor. The number of ideals of $R$ maximal by inclusion among those strictly contained in $J$ is

$$
\sum_{\substack{1\leq i\leq n\\ d_i>0}} \frac{|F_i|^{d_i}-1}{|F_i|-1}.
$$

The sum is zero if every $d_i$ is zero.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Subrings not required to contain 1](../../../rings-and-fields/subring.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md)
- [Sum, intersection and product of two ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Proof depends on

- [Field idempotents split every ideal inside the Jacobson radical](radical-subideal-decomposition.md)

## Sources

- E. Swartz and N. J. Werner, Covering numbers of commutative rings, J. Pure Appl. Algebra 225 (2021), article 106622, doi:10.1016/j.jpaa.2020.106622; arXiv:2008.13218v1, first assertion of Theorem 4.6, p. 9.
