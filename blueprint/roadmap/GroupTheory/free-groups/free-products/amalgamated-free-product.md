# Amalgamated free product (pushout of groups)

Let $H$ be a monoid, let $(G_i)_{i\in I}$ be a family of monoids and let $\varphi_i:H\to G_i$ be monoid homomorphisms. The **pushout** $\ast_H G_i$ is the quotient of the binary free product $\bigl(\ast_{i\in I}G_i\bigr)\ast H$ by the smallest congruence that identifies, for every $i\in I$ and $h\in H$, the element $\varphi_i(h)$ of the $i$-th factor with the element $h$ of the factor $H$.

**Properties (not part of the linked definition).** Its canonical maps $\iota_i:G_i\to\ast_H G_i$ and $\beta:H\to\ast_HG_i$ satisfy $\iota_i\circ\varphi_i=\beta$, and they are universal: for every monoid $K$, every family of homomorphisms $f_i:G_i\to K$ and every homomorphism $k:H\to K$ with $f_i\circ\varphi_i=k$ for all $i$ there is exactly one homomorphism $\ast_HG_i\to K$ restricting to the $f_i$ and to $k$.

When the $G_i$ and $H$ are groups the pushout is a group. When moreover every $\varphi_i$ is injective it is the **amalgamated free product** of the $G_i$ over $H$. For two factors one writes $G_1\ast_HG_2$.

**Remark (not stated by the linked declaration).** For empty $I$ the pushout is canonically isomorphic to $H$, and for trivial $H$ it is canonically isomorphic to the free product $\ast_{i\in I}G_i$. These identifications follow from the universal property.

## Background

- [Free product of monoids and groups](free-product.md): the case of trivial $H$.

## Sources

- At the Mathlib revision below, the canonical-map identity, universal property and group structure are given by `Monoid.PushoutI.of_comp_eq_base`, `Monoid.PushoutI.lift`, `Monoid.PushoutI.lift_of`, `Monoid.PushoutI.lift_base`, `Monoid.PushoutI.hom_ext` and the `Group` instance in `Mathlib.GroupTheory.PushoutI`.
- Mathlib, [`Monoid.PushoutI`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PushoutI.lean#L59 "Monoid.PushoutI").
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 1.3.6 and Theorem 1.3.9 (two factors).
