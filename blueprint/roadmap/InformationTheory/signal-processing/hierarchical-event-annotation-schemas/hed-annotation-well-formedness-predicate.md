# Schema-relative well-formedness of HED annotation trees

Schema-relative well-formedness constrains a parsed HED annotation tree so that every tag resolves legally under the schema, obeys extension, value, uniqueness, and duplicate rules after definition unfolding, and respects HED temporal-scope syntax.

**Definition.** Let $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$ be a finite standard HED tree schema and let $\mathcal{D}$ be a finite non-recursive definition table mapping declared definition names (with optional `#` placeholder slot) to well-formed HED tag-group bodies containing no `Def`, `Def-expand`, or `Definition` tags. Define two canonical rewriting maps on syntax trees $e \in \mathcal{T}_{\mathrm{HED}}$:

- **Tag-form canonicalization** $\operatorname{expand}_{\mathcal{S}}(e)$ replaces every atomic tag resolving to schema node $v \in V$ (with optional value or extension suffix $s$) by its unique canonical long-form path $\pi(v)$ (retaining suffix $s$).
- **Definition unfolding** $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$ first applies $\operatorname{expand}_{\mathcal{S}}$ and then replaces every declared `Def/name` (or placeholder instance `Def/name/val`) by the canonicalized group $\mathrm{Group}(\mathrm{Atom}(\pi(\mathsf{Def\text{-}expand})/\mathrm{name}[/\mathrm{val}]),\, \operatorname{expand}_{\mathcal{S}}(\mathcal{D}(\mathrm{name})[\# \mapsto \mathrm{val}]))$, substituting `val` for `#` when a placeholder is present and writing the `Def-expand` tag itself in canonical long form $\pi(\mathsf{Def\text{-}expand})$ (HED Specification v3.3.0, Sections 3.2.8.2 and 5.2.2).

This predicate models the core event-level validation rules of HED Specification v3.3.0 (abstracting away sidecar curly-brace assembly and character-encoding details). An event tree $e \in \mathcal{T}_{\mathrm{HED}}$ is **schema-well-formed**, written $\mathcal{S}, \mathcal{D} \vdash e\;\mathsf{wf}$, if all five rules hold:

1. **Tag resolution, values, and valid extensions (evaluated on $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$):** Every atomic tag $\tau$ in $e$ and in $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$ is one of: (a) a schema node $v \in V$ (short form or path suffix of $\pi(v)$); (b) a valued tag $v / \mathrm{val}$ where $v$ has a child $w$ with $\mathsf{takesValue} \in \mathrm{Attr}(w)$ and $\mathrm{val} \in \mathrm{Dom}_{\mathrm{Unit}(w)}$ (Section 3.2.4); or (c) an extension $v / \mathrm{ext}$ where $v$ (or an ancestor) carries $\mathsf{extensionAllowed}$ **and** no slash-component of $\mathrm{ext}$ is already a node name in $V$ (Section 3.2.5 and Appendix B.1, `TAG_EXTENSION_INVALID`).

2. **Required specialization (evaluated on $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$):** No atomic tag in $e$ or in $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$ terminates at a node $v \in V$ with $\mathsf{requireChild} \in \mathrm{Attr}(v)$ without a child, value, or extension (`TAG_REQUIRES_CHILD`).

3. **Uniqueness (evaluated on $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$):** Every node $v \in V$ with $\mathsf{unique} \in \mathrm{Attr}(v)$ appears at most once in $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$ (`TAG_NOT_UNIQUE`).

4. **No duplicate sibling expressions (evaluated on $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$):** No top-level event list or parenthesized group of $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e)$ contains two identical canonical sibling tags or sibling groups (`TAG_EXPRESSION_REPEATED`, Section 3.2.7.4).

5. **Definition and temporal-scope group structure:** Every `Def/name[/val]` or `(Def-expand/name[/val], (body))` group references a declared entry of $\mathcal{D}$ (with placeholder value `val` if and only if the definition takes a placeholder, with `val` belonging to the unit-class domain $\mathrm{Dom}_{\mathrm{Unit}(w)}$ of the `#` placeholder node in $\mathcal{D}(\mathrm{name})$, and with `body` canonical-equal to $\operatorname{expand}_{\mathcal{S}}(\mathcal{D}(\mathrm{name})[\# \mapsto \mathrm{val}])$ for `Def-expand`). Anchored temporal markers `Onset`, `Offset`, and `Inset` appear only in top-level tag groups `(anchor, Onset[, (tags)])`, `(anchor, Offset)`, or `(anchor, Inset[, (tags)])`, where `anchor` is either a `Def/name[/val]` tag or a `(Def-expand/name[/val], (body))` group (Sections 3.2.8.2–3.2.8.3 and 5.2.2–5.3.2). Unanchored temporal markers `Duration` and `Delay` appear only in top-level tag groups `(Duration/delta[, Delay/d], (tags))` or `(Delay/d, (tags))` ($\delta > 0, d \ge 0$) with **no** definition anchor (Sections 5.3.3–5.3.4).

## Depends on

- [Unique canonical paths and short-to-long bijection in HED tree schemas](hed-schema-acyclicity-and-unique-canonical-paths.md)
- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)

## Proof depends on

- [Unique canonical paths and short-to-long bijection in HED tree schemas](hed-schema-acyclicity-and-unique-canonical-paths.md)
- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Sections 2.4 and 3.2, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Sections 3.2.4–3.2.8, [03_HED_formats.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md), Sections 5.1–5.3, [05_Advanced_annotation.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/05_Advanced_annotation.md), and Appendix B.1 (`TAG_EXTENSION_INVALID`, `TAG_NOT_UNIQUE`, `TAG_EXPRESSION_REPEATED`, `TEMPORAL_TAG_ERROR`), [Appendix_B.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/Appendix_B.md).
