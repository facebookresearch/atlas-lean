# A finite group grading that induces every abelian grading

Here an **order** is a commutative ring $A$ with identity whose additive group is isomorphic to $\mathbb Z^n$ for a nonnegative integer $n$. It is **reduced** if zero is its only nilpotent element.

Write abelian groups of degrees multiplicatively. A $\Gamma$-grading of $A$ consists of additive subgroups $B_\gamma$ indexed by $\gamma\in\Gamma$. Each element of $A$ has a unique expression as a sum of components with finite support, one component in each $B_\gamma$, and $xy\in B_{\gamma\eta}$ whenever $x\in B_\gamma$ and $y\in B_\eta$. Zero components are allowed.

**Theorem (Lenstra–Silverberg, 1.3).** For a reduced order $A$ there exist a finite abelian group $\Gamma$ and a $\Gamma$-grading $B$ of $A$ with the following universal property. Given any abelian group $\Delta$ and any $\Delta$-grading $C$ of $A$, exactly one group homomorphism $f:\Gamma\to\Delta$ satisfies

$$C_\delta=\bigoplus_{\gamma\, :\, f(\gamma)=\delta}B_\gamma\qquad(\delta\in\Delta).$$

The equality is inside the additive group of $A$: the new component collects all the old ones whose degrees map to $\delta$, and an empty fiber gives zero. Only the universal grading group is required to be finite; neither surjectivity of $f$ nor finiteness of $\Delta$ is required.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md): the grading groups $\Gamma$ and $\Delta$ are abelian groups, written multiplicatively, and $f$ is a homomorphism between them.
- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md): an order is such a ring whose additive group is free of finite rank over $\mathbb Z$.
- A finite basis over $\mathbb Z$ in the sense of [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md) gives the additive group in the definition of order. The ring need not be a domain; rank zero is also allowed.
- The [Nilradical of a commutative ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md) is the ideal of elements having a positive power equal to zero; the reducedness hypothesis says that this ideal vanishes.
- [Internal grading of a semiring](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/internal-ring-grading.md): a $\Gamma$-grading of $A$ is such a grading, indexed by the abelian group $\Gamma$ and written multiplicatively. That page also asks for $1$ to lie in the neutral degree; for a grading by a group this follows from the other axioms, so it agrees with the definition given here. Regrouping along a homomorphism, as in the formula above, defines the induced grading (Definitions 1.1–1.2).

## Proof depends on

- Example 3.4 equips the additive group with the lattice inner product $\langle x,y\rangle=\sum_\sigma\sigma(x)\overline{\sigma(y)}$ over the ring maps $A\to\mathbb C$, and Theorem 8.1 gives a finite orthogonal decomposition $A=\bigoplus_{s\in S}L_s$ with nonzero summands that refines every orthogonal decomposition by a unique map of index sets.
- Starting with the [Presentation of a free abelian group of finite rank](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presentation-of-free-abelian-groups.md) on $S$, impose $s t=u$ whenever a product from $L_s$ and $L_t$ has a nonzero $L_u$-component, so collecting summands by their images in the resulting group $\Gamma$ respects multiplication (§9).
- The images of the generators have nonzero components, so the degrees of the nonzero pieces generate $\Gamma$; Proposition 3.9(i) says that this subgroup is finite for any abelian-group grading of a reduced order.
- By Proposition 5.8 the pieces of any target grading are mutually orthogonal in distinct degrees, so its unique labeling of $S$ satisfies the product relations and [Homomorphisms out of a presented group (von Dyck's theorem)](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md) gives the unique homomorphism inducing that grading (§9).

## Expansion

Formalize the orthogonal summands, the abelian group presented by their product relations, and the equality of the induced and prescribed components for each target grading.

## Sources

- H. W. Lenstra, Jr. and A. Silverberg, [*Universal gradings of orders*](https://doi.org/10.1007/s00013-018-1228-3), *Archiv der Mathematik* **111** (2018), no. 6, 579–597. Locators for [arXiv:1706.04233v2](https://arxiv.org/abs/1706.04233v2): order convention p. 1; Definitions 1.1–1.2 and Theorem 1.3 p. 2; Example 3.4 p. 5; Proposition 3.9 p. 6; Proposition 5.8 p. 8; Theorem 8.1 and §9 p. 11.
