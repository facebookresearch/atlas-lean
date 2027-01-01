# Linear extension from the positive cone of a vector lattice

Let $U,V$ be real vector spaces. Suppose $U$ has a translation-invariant partial order in which multiplication by a nonnegative scalar preserves order and every pair has a least upper bound and a greatest lower bound. Put $U_+=\{u\in U:0\le u\}$. No order on $V$ is required.

A map $T:U_+\to V$ extends to a real linear map on $U$ if and only if

$$
T(u+v)=T(u)+T(v),\qquad T(tu)=tT(u)
$$

for all $u,v\in U_+$ and every real $t>0$. In that case the extension is unique. Its value at $u-v$ is $T(u)-T(v)$ for any $u,v\in U_+$.

## Depends on

- [Module over a semiring](../../modules/module.md)
- [Linear map](../../modules/linear-map.md)
- [Partially ordered set](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md): cancellation in the additive groups of $U$ and $V$ gives independence of the difference representation. The decomposition into positive and negative parts is the lattice identity in §352D below.

## Sources

- D. H. Fremlin, *Measure Theory*, vol. 3, chapter 35, *Riesz Spaces*, [§355, Lemma 355D and proof, p. 39](https://www1.essex.ac.uk/maths/people/fremlin/chap35.pdf#page=39) (section dated 1 December 2007), for the equivalence, uniqueness and difference formula. See [351A and 351C, pp. 1–2](https://www1.essex.ac.uk/maths/people/fremlin/chap35.pdf#page=1) for the ordered vector space and its positive cone, and [352A, 352C and 352D, pp. 8–9](https://www1.essex.ac.uk/maths/people/fremlin/chap35.pdf#page=8) for the lattice hypotheses and the difference of the positive and negative parts.
- Mathlib, [`posPart_sub_negPart`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/PosPart.lean#L145-L148), the additive version of `oneLePart_div_leOnePart`, for the difference identity in a lattice-ordered additive group.
