# Canonical short-to-long expansion and Def-expand unfolding equivalence

Rewriting every short-form or partial-path tag to its unique canonical long-form path is an idempotent subsumption isomorphism, and unfolding `Def/name` to `(Def-expand/name, expanded-body)` is idempotent and preserves temporal anchors and well-formedness.

**Theorem.** Let $\mathcal{S}$ be a finite standard HED tree schema with canonical path bijection $\pi : V \to \Pi(\mathcal{S})$, let $\mathcal{D}$ be a finite non-recursive definition table, and let $\operatorname{expand}_{\mathcal{S}}$ and $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}$ be the tag-form canonicalization and definition-unfolding maps defined in the well-formedness specification. Then for all well-formed expressions $e, e_1, e_2$:

1. **Canonical tag-form expansion:** $\mathcal{S}, \mathcal{D} \vdash \operatorname{expand}_{\mathcal{S}}(e)\;\mathsf{wf}$, $\operatorname{expand}_{\mathcal{S}}(\operatorname{expand}_{\mathcal{S}}(e)) = \operatorname{expand}_{\mathcal{S}}(e)$, and $\operatorname{expand}_{\mathcal{S}}$ is a subsumption isomorphism:

$$
e_1 \preceq_{\mathcal{S}} e_2 \iff \operatorname{expand}_{\mathcal{S}}(e_1) \preceq_{\mathcal{S}} \operatorname{expand}_{\mathcal{S}}(e_2).
$$

2. **Anchor-preserving `Def-expand` unfolding:** Under $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}$ (which writes $\pi(\mathsf{Def\text{-}expand})/\mathrm{name}[/\mathrm{val}]$ in canonical long form and substitutes placeholder values into the expanded body):
   - every `Onset`/`Offset`/`Inset` group anchored by `Def/name[/val]` is rewritten to a group anchored by the valid canonical $(\pi(\mathsf{Def\text{-}expand})/\mathrm{name}[/\mathrm{val}],\, \operatorname{expand}_{\mathcal{S}}(\mathcal{D}(\mathrm{name})[\# \mapsto \mathrm{val}]))$ group (HED Specification v3.3.0, Sections 5.2.2 and 5.3.1);
   - $\mathcal{S}, \mathcal{D} \vdash \operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)\;\mathsf{wf}$ (since rules 1–4 are evaluated on $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$ and rule 5 validates placeholder values against the target placeholder domain);
   - $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}$ is strictly idempotent: $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)) = \operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$.

**Proof sketch.** For part 1, because $\pi$ is a bijection between $V$ and $\Pi(\mathcal{S})$, every short-form or suffix-form tag resolves to the exact same schema node $v \in V$ before and after $\operatorname{expand}_{\mathcal{S}}$, preserving all validation predicates and every atomic and structural subsumption comparison. For part 2, every tag in $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$ (including $\pi(\mathsf{Def\text{-}expand})$ and every tag in each substituted definition body) is already in canonical long form and no `Def` atom remains (as $\mathcal{D}$ is non-recursive), so applying $\operatorname{expand}_{\mathcal{S}}$ and `Def`-substitution a second time is the identity. Rule 5 explicitly admits the canonical `(Def-expand/name[/val], (body))` group anchor, preserving well-formedness on every temporal-scope group.

## Depends on

- [Schema-relative well-formedness of HED annotation trees](hed-annotation-well-formedness-predicate.md)
- [Taxonomic subsumption on DAG ontologies and HED syntax trees](dag-taxonomy-subsumption-preorder.md)

## Proof depends on

- [Schema-relative well-formedness of HED annotation trees](hed-annotation-well-formedness-predicate.md)
- [Taxonomic subsumption on DAG ontologies and HED syntax trees](dag-taxonomy-subsumption-preorder.md)
- [Unique canonical paths and short-to-long bijection in HED tree schemas](hed-schema-acyclicity-and-unique-canonical-paths.md)
- [Partial-order properties and polynomial-time decidability of DAG subsumption](dag-taxonomy-subsumption-partial-order-and-decidability.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Sections 2.2 and 3.1, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Sections 3.2.2 and 3.2.8.2, [03_HED_formats.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md), and Section 5.2.2, [05_Advanced_annotation.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/05_Advanced_annotation.md).
