# Recovering the second group law from a regular subgroup

Fix a group $(A,\cdot)$, with identity $1$, and write its multiplication by juxtaposition. In the holomorph use pairs $(f,a)$ with $f\in\operatorname{Aut}(A,\cdot)$ and $a\in A$, in that order. Their product and their left action on $A$ are

$$(f,a)(g,b)=(fg,\,a f(b)),\qquad (f,a)\cdot x=a f(x),$$

where $fg$ applies $g$ first. A subgroup $H$ is *regular* for this action if for each $x\in A$ exactly one element of $H$ sends $x$ to $1$.

Suppose a second group law $\circ$ makes $A$ a skew left brace: $a\circ(bc)=(a\circ b)a^{-1}(a\circ c)$, where the inverse is for $\cdot$. For each $a$ set $\lambda_a(b)=a^{-1}(a\circ b)$. Then the pairs $(\lambda_a,a)$, as $a$ ranges over $A$, form a regular subgroup of the holomorph.

Conversely, let $H$ be any regular subgroup. The restriction to $H$ of the second-coordinate map $\pi_2(f,a)=a$ is a bijection of sets. Write $(f_a,a)$ for the unique element of $H$ over $a$. The rule

$$a\circ b=a f_a(b)$$

makes $(A,\cdot,\circ)$ a skew left brace, and $a\mapsto(f_a,a)$ identifies the group $(A,\circ)$ with $H$. The original group $(A,\cdot)$ need not be abelian or finite.

## Depends on

- [Skew brace](../is-skew-brace.md), with its additive group written here as $(A,\cdot)$ and its other law as $\circ$.
- [Automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for the first coordinate and its composition law.
- [Holomorph of a group](../../../../GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs/holomorph-of-a-group.md), written with the automorphism coordinate first rather than last.
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md), for regularity under the displayed action.
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the identification of $H$ with the second group.
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md), for the regular subgroups of the holomorph.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for the second-coordinate map restricted to a regular subgroup.
- [Group](../../../../GroupTheory/group-basics/group.md), for the fixed group and the second group law.

## Proof depends on

- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), with the two coordinates exchanged in the displayed product.
- [The image of a group homomorphism is a subgroup](../../../../GroupTheory/group-basics/homomorphism-image-subgroup.md), applied to $a\mapsto(\lambda_a,a)$ on the second group.
- Guarnieri–Vendramin, Remark 1.8 and Corollary 1.10 (v3, p. 4): $\lambda:(A,\circ)\to\operatorname{Aut}(A,\cdot)$ is a homomorphism, and $a\lambda_a(b)=a\circ b$.
- Guarnieri–Vendramin, (4.1), Lemma 4.1 and proof of Theorem 4.2 (v3, p. 9): regularity makes the second projection bijective, so the subgroup multiplication transports to $A$ along it.

## Expansion

Formalize both directions of Theorem 4.2 (arXiv:1511.03171v3, p. 9). In the reverse direction transport the product along the bijection of Lemma 4.1 before using the second projection as a group isomorphism.

## Sources

- L. Guarnieri and L. Vendramin, [*Skew braces and the Yang–Baxter equation*](https://doi.org/10.1090/mcom/3161), *Mathematics of Computation* **86** (2017), no. 307, 2519–2534. Locators in the authors’ [arXiv:1511.03171v3](https://arxiv.org/pdf/1511.03171v3): Definition 1.1, p. 3; Remark 1.8 and Corollary 1.10, p. 4; (4.1), Lemma 4.1 and Theorem 4.2, p. 9. Immediately before Theorem 4.2 the authors trace the construction to Bachiller and describe it as generalizing a result of Catino and Rizzo.
