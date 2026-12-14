# Gluing local moduli spaces in the Keel–Mori theorem

**Lemma.** Let $\mathcal{X}$ be an algebraic stack with finite [inertia morphism](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md). Fix a set $I$ and morphisms $g_i \colon \mathcal{X}_i \to \mathcal{X}$ given by the [étale-local covering lemma](etale-local-well-nigh-affine-covering-for-finite-inertia.md), and fix morphisms $f_i \colon \mathcal{X}_i \to M_i$ given by the [affine categorical moduli-space lemma](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md). Put $\mathcal{X}_{ij}=\mathcal{X}_i \times_{\mathcal{X}} \mathcal{X}_j$ for $i,j\in I$.

There exist schemes $M_{ij}$ and uniform categorical moduli morphisms $f_{ij} \colon \mathcal{X}_{ij}\to M_{ij}$ such that the two projections from $\mathcal{X}_{ij}$ descend to separated [étale morphisms](../../schemes-and-morphisms/etale-morphism-of-schemes.md) $M_{ij}\to M_i$ and $M_{ij}\to M_j$, and both resulting squares are cartesian. Set

$$
U=\coprod_{i\in I}M_i,\qquad R=\coprod_{(i,j)\in I\times I}M_{ij}.
$$

The induced morphism $R\to U\times U$ is an [étale equivalence relation](../algebraic-spaces/etale-equivalence-relation-presentation-of-an-algebraic-space.md). Its [quotient](../algebraic-spaces/quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md) $M=U/R$ is an algebraic space. There exists a uniform categorical moduli morphism $f\colon\mathcal{X}\to M$ such that $f\circ g_i$ equals the composite $\mathcal{X}_i\xrightarrow{f_i}M_i\to M$ and

$$
\mathcal{X}_i\cong M_i\times_M\mathcal{X}
$$

over $\mathcal{X}$ and $M_i$ for every $i$. The morphism $f$ is separated, quasi-compact, and a universal homeomorphism, meaning that for every morphism of algebraic stacks $\mathcal{Z} \to M$, the base-changed map $|\mathcal{Z} \times_M \mathcal{X}| \to |\mathcal{Z}|$ on underlying topological spaces is a homeomorphism.

For an algebraically closed field $k$, let $C_k$ be the set of isomorphism classes of objects of $\mathcal{X}(k)=\operatorname{Mor}(\operatorname{Spec}k,\mathcal{X})$. Each $f_i$ induces a bijection from the set of isomorphism classes of $\mathcal{X}_i(k)$ to $M_i(k)$, and this remains true after any algebraic-space base change of $f_i$. The maps $M_i(k)\to C_k$ induced by $g_i$ give an identification

$$
R(k)=U(k)\times_{C_k}U(k).
$$

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Étale equivalence relation presentation of an algebraic space](../algebraic-spaces/etale-equivalence-relation-presentation-of-an-algebraic-space.md)
- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Uniform categorical moduli spaces of well-nigh affine stacks](uniform-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Separated étale descent over well-nigh affine stacks](separated-etale-descent-over-well-nigh-affine-stacks.md)
- [Étale-local well-nigh affine covering for finite inertia](etale-local-well-nigh-affine-covering-for-finite-inertia.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Quotient of an étale equivalence relation is an algebraic space](../algebraic-spaces/quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)

## Proof depends on

- [Étale-local well-nigh affine covering for finite inertia](etale-local-well-nigh-affine-covering-for-finite-inertia.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Uniform categorical moduli spaces of well-nigh affine stacks](uniform-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Separated étale descent over well-nigh affine stacks](separated-etale-descent-over-well-nigh-affine-stacks.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Quotient of an étale equivalence relation is an algebraic space](../algebraic-spaces/quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- Tag 0DUT: the cited Morphisms of Stacks lemmas on base change of separated, étale, and stabilizer-preserving morphisms, and on universally injective morphisms and geometric points.
- Tag 0DUT: triple-overlap composition, identity, inversion, and the cited Groupoids lemma recognizing an étale equivalence relation.
- Tag 0DUT: descent of the canonical morphism, cartesianness of the local squares, and descent of categorical factorizations after flat base change.

## Expansion

Establish the externally cited base-change and geometric-point lemmas and the étale-equivalence-relation criterion. Complete the verifications of base-change compatibility and commutativity in the construction of $f$, the cartesian-square argument, and the agreement and uniqueness of local categorical factorizations. Establish descent of separatedness, quasi-compactness, and the universal-homeomorphism property. These steps complete the argument beyond the local moduli and covering results; the geometric-point assertions above record the local bijections and overlap identification used in the source's proof.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Theorem and its proof ([Tag 0DUT](https://stacks.math.columbia.edu/tag/0DUT)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, definition of a universal homeomorphism ([Tag 0CI7](https://stacks.math.columbia.edu/tag/0CI7)).
