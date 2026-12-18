# The nonzero-radical case for commutative σ-elementary rings of finite covering number

Let $R$ be a commutative ring with identity. A cover of $R$ is a family of proper subrings whose union is $R$. Each covering subring must be an additive subgroup closed under multiplication; it need not contain $1_R$ or have an identity of its own. Assume a finite cover exists, and write $\sigma(R)$ for the least size of one. Call $R$ *$\sigma$-elementary* if $\sigma(R)<\sigma(R/I)$ for every nonzero ideal $I$ of $R$: no such quotient can be covered by $\sigma(R)$ or fewer proper subrings, including when the quotient has no finite cover.

**Theorem (Swartz–Werner, Theorem 4.8(2)).** If $R$ is $\sigma$-elementary and its Jacobson radical $J=J(R)$ is nonzero, then there exists a finite field $\mathbb F_q$ for which $R$ is isomorphic, as a ring, to

$$
\left\{\begin{pmatrix}a&b&c\\0&a&0\\0&0&a\end{pmatrix}: a,b,c\in\mathbb F_q\right\}.
$$

In coordinates this ring is $\mathbb F_q\oplus\mathbb F_q^2$, with componentwise addition and product $(a,u)(a',u')=(aa',au'+a'u)$. The matrices with zero diagonal form its square-zero radical, and the diagonal entry identifies the quotient with $\mathbb F_q$. It is the quotient, not the ring with nonzero radical, that is semisimple.

## Depends on

- The ambient ring is a [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md); covers use [Subrings not required to contain 1](../../../rings-and-fields/subring.md).
- The comparison uses every nonzero [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md) and the corresponding [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md). Here $J(R)$ is the [Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md).
- In the matrix model the radical has zero product with itself in the sense of [Sum, intersection and product of two ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md), and the diagonal entry gives the [Residue field of a local ring](../../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md); for $q=p^d$ with $p$ prime and $d\ge1$, see [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md).

## Proof depends on


- Theorem 3.12 produces a finite quotient of prime characteristic with square-zero Jacobson radical and the same covering number, so $\sigma$-elementarity forces the kernel to be zero (v1, p. 6).
- Write $R=S\oplus J$ additively using the semisimple complement from Theorem 3.6, where $S$ is a product of finite fields by [Artin–Wedderburn decomposition of a semisimple algebra](../artin-wedderburn.md); as $\sigma(R)<\sigma(R/J)$, Theorems 4.5–4.6 show that exactly one field factor acts nontrivially on $J$ and that $J$ has dimension two over it (v1, pp. 5–9).
- In the proof on p. 10, quotienting out the sum of the field factors that annihilate $J$ leaves the covering number unchanged: covers lift from the quotient, and a minimum cover by subrings $S\oplus I$ with $I$ a maximal proper $R$-submodule of $J$ restricts to a cover on the surviving field factor plus $J$; hence the discarded ideal is zero.
- [Subring covers lift from a quotient](quotient-cover-lifting.md)
- [Counting maximal proper subideals of the Jacobson radical](radical-maximal-subideal-count.md)
- [Removing inactive field factors preserves the covering number](inactive-factors-covering-number.md)

## Related results

- [The minimum number of proper subrings covering a finite full matrix ring](https://github.com/facebookresearch/atlas-lean/blob/4e6bc4848924a6146340c9e326893d51a6b1bc14/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/subring-covers-of-finite-matrix-rings/covering-number.md) concerns the entire matrix ring; the commutative ring above is a particular subring of a matrix ring.

## Expansion

- **Finite square-zero reduction.** Establish Theorem 3.12: a ring of finite covering number has a finite quotient of prime characteristic with square-zero Jacobson radical and the same covering number. The defining strict inequality for a σ-elementary ring then forces the quotient kernel to vanish.
- **Semisimple complement.** Establish the existence of the complement by Theorem 3.6 and use commutativity to obtain uniqueness. The existing Artin–Wedderburn link identifies the complement as a product of finite fields once it exists.
- **Covers and the active field factor.** Theorem 4.5(1) uses the strict inequality for the quotient by the nonzero radical to show that the radical can be covered by proper ideals of the ambient ring. Theorem 4.5(2) and its proof must supply a minimum ring cover by the complement plus maximal proper subideals of the radical. The maximal-subideal count is linked; what remains is the minimum radical-cover formula of Theorem 4.4 and the comparison in Theorem 4.6 that forces exactly one field factor to act nontrivially, with radical dimension two over it.
- **Removing the inactive factors.** Once the minimum cover and the active factor are established, the linked quotient argument gives equality of covering numbers. The defining strict inequality then forces the discarded ideal to be zero. With only the active field left, choosing a basis of the square-zero radical identifies the multiplication with the displayed matrix model.

## Sources

- E. Swartz and N. J. Werner, *Covering numbers of commutative rings*, *J. Pure Appl. Algebra* **225** (2021), no. 8, article 106622. DOI `10.1016/j.jpaa.2020.106622`; Zbl 1478.16015. Locators for [arXiv:2008.13218v1](https://arxiv.org/abs/2008.13218v1): cover conventions and Definition 1.3 on p. 2; Theorem 3.12 on p. 6; Theorems 4.5–4.6 on pp. 8–9; Theorem 4.8(2) and the quotient argument on p. 10.
