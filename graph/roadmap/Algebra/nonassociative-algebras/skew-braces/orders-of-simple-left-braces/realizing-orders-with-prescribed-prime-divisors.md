# Realizing orders of simple left braces with prescribed prime divisors

A **left brace** $(B,+,\cdot)$ has abelian addition and a group law $\cdot$ satisfying $a\cdot(b+c)+a=a\cdot b+a\cdot c$. Write $\lambda_a(b)=a\cdot b-a$. A brace ideal is an additive subgroup invariant under every $\lambda_a$ and normal in $(B,\cdot)$. The brace is **simple** if it is nonzero and its only ideals are $\{0\}$ and $B$.

**Theorem (Cedó–Jespers–Okniński, Theorem 1.1).** Fix a list $p_1,\ldots,p_n$ of pairwise distinct primes, with $n>1$. There are positive integers $\ell_1,\ldots,\ell_n$ depending only on these primes with the following property. For every choice of integers $m_i\ge\ell_i$ for $1\le i\le n$, there exists a finite simple left brace $B$ of order

$$
|B|=\prod_{i=1}^n p_i^{m_i}
$$

such that $(B,\cdot)$ is metabelian and every Sylow subgroup of $(B,\cdot)$ is abelian. The thresholds are chosen before the exponents; the brace itself may depend on the exponent tuple. Simplicity is a condition on brace ideals, not simplicity of the multiplicative group.

## Depends on

- [Skew brace](../is-skew-brace.md) gives the compatibility law; in a left brace the additive group is also an [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md).
- Each $\lambda_a$ belongs to the [Automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md) of $(B,+)$. For an additive subgroup stable under these maps to be a brace ideal it must also be a [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md) for multiplication.
- For $G=(B,\cdot)$, being one of the [Metabelian groups](../../../../Geometry/geometric-group-theory/finite-permutation-approximations/permutation-stability/metabelian.md) means that $[G,G]$, the [Commutator subgroup of a group](../../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md), is abelian. The [Sylow p-subgroup: a maximal p-subgroup](../../../../GroupTheory/sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) condition is imposed separately at each prime divisor of $|G|$: elements in any one of these Sylow subgroups commute with one another.

## Proof depends on

- Proposition 2.3 gives the required multiplicative properties for the authors’ asymmetric product: its multiplication is a [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) of abelian groups, and in this construction the factors of pairwise coprime prime-power orders provide abelian Sylow subgroups.
- Theorem 3.3 tests simplicity of the constructed brace by bijectivity of $f_i-\mathrm{id}$ for every cyclically indexed isometry $f_i$, which the companion matrices in the proof on p. 12 ensure.
- On p. 13 the authors write each sufficiently large $m_i$ as a multiple of the chosen vector-space dimension plus a positive remainder, choosing the multiplicities and remainders so the asymmetric product has exactly the prescribed order.

## Expansion

Construct the brace for an arbitrary tuple beyond the thresholds and verify the ideal condition independently of the properties of its multiplicative group.

## Related results

- [When the two brace laws give the same element orders](https://github.com/facebookresearch/atlas-lean/blob/97081aa0ba4832dbcff39b5e790666a8535ffdad/graph/roadmap/Algebra/nonassociative-algebras/skew-braces/element-orders-in-finite-left-braces/matching-element-orders.md) compares the two orders of an element in a prime-power brace; it does not construct braces with several prescribed prime divisors.
- [The number of skew braces of squarefree order with prescribed group types](https://github.com/facebookresearch/atlas-lean/blob/713e50dad4b8fd2dc2be63533e9a728d22252cce/graph/roadmap/Algebra/nonassociative-algebras/skew-braces/counting-skew-braces-of-squarefree-order/the-count-with-fixed-group-types.md) counts isomorphism classes for squarefree order and fixed additive and multiplicative groups, rather than realizing orders by simple braces.

## Sources

- Ferran Cedó, Eric Jespers and Jan Okniński, [*An abundance of simple left braces with abelian multiplicative Sylow subgroups*](https://doi.org/10.4171/rmi/1168), *Revista Matemática Iberoamericana* **36** (2020), no. 5, 1309–1332. Locators for [arXiv:1807.06408v1](https://arxiv.org/pdf/1807.06408v1): left brace law on p. 1, Theorem 1.1 on p. 2, brace ideals and simplicity on pp. 3–4, Proposition 2.3 on p. 5, Theorem 3.3 on p. 8 and proof of Theorem 1.1 on pp. 12–13.
