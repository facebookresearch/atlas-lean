# Structure theorem for finitely generated modules over a principal ideal domain, invariant factor form

Let $R$ be a [principal ideal domain](../../RingTheory/factorization-domains/principal-ideal-ring.md) and $M$ a [finitely generated](../../RingTheory/modules/finitely-generated-module.md) $R$-module. Then there are natural numbers $r$ and $k$ and elements $a_1, \dots, a_k$ of $R$, each nonzero and not a unit, with $a_1 \mid a_2 \mid \cdots \mid a_k$, such that

$$
M \cong R^r \oplus R/(a_1) \oplus \cdots \oplus R/(a_k)
$$

as $R$-modules, where $R/(a_i)$ is the [quotient module](quotient-module.md) of $R$ by the [ideal](../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md) $(a_i)$. The elements $a_i$ are the *invariant factors* of $M$.

## Expansion

The proof presents $M$ as a quotient $R^n/N$ of a finitely generated free module, chooses [aligned bases](../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/exists-smith-normal-form-dvd-chain.md) $e_1, \dots, e_n$ of $R^n$ and $d_1 e_1, \dots, d_m e_m$ of $N$ with $d_1 \mid \cdots \mid d_m$, and reads off $R^n/N \cong R/(d_1) \oplus \cdots \oplus R/(d_m) \oplus R^{n-m}$ from the [first isomorphism theorem](first-isomorphism-theorem-modules.md); the summands with $d_i$ a unit are zero and are dropped. Over $\mathbb{Z}$ this is the invariant factor form of the [fundamental theorem of finitely generated abelian groups](../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md).

That the ideals $(a_i)$ and the number $r$ are determined by $M$ is a separate result: see [uniqueness of the invariant factors](uniqueness-of-invariant-factors.md).

Statement prerequisites:

- [Principal ideal ring and principal ideal domain](../../RingTheory/factorization-domains/principal-ideal-ring.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../rings-and-fields/domain.md)
- [Finitely generated module](../../RingTheory/modules/finitely-generated-module.md)
- [Ideal of a ring](../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient module](quotient-module.md)

Proof prerequisites:

- [Smith normal form with a divisibility chain](../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/exists-smith-normal-form-dvd-chain.md)
- [First isomorphism theorem for modules](first-isomorphism-theorem-modules.md)

## Sources

- Keith Conrad, *Modules over a PID*, expository notes, https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf, Theorem 2.14, Corollary 2.16 and Theorem 4.1.
- Paul Garrett, *Abstract Algebra*, course notes 2023–24, https://www-users.cse.umn.edu/~garrett/m/algebra/, section 10.1, Theorem 1.0.1, and sections 11.4–11.5.
