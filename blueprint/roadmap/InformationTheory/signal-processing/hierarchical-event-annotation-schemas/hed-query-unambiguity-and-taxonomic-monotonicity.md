# Unambiguous query semantics and monotonicity of positive HED queries

Over well-formed, temporally valid HED event streams, query evaluation is a uniquely defined function invariant under short/long rewriting and sibling reordering, and every negation-free query is monotone under query coarsening and sort-preserving annotation specialization.

**Theorem.** Let $\mathcal{S}$ be a finite standard HED tree schema, $\mathcal{D}$ a non-recursive definition table, and $\mathcal{E}$ a well-formed, temporally valid raw event stream. Then:

1. **Unambiguous denotation and representation invariance:** Every query $Q \in \mathcal{Q}(\mathcal{S})$ assigns a unique answer subset $\llbracket Q \rrbracket_{\mathcal{S}}(\mathcal{E}) \subseteq \{1, \dots, N\}$, invariant under switching tags between short and canonical long forms and under permuting sibling items inside any event or parenthesized group.

2. **Taxonomic monotonicity of positive queries:** Let $\mathcal{Q}^+(\mathcal{S})$ be the negation-free fragment of $\mathcal{Q}(\mathcal{S})$ (built from $q_v$, group-scoped conjunction, $\wedge$, and $\vee$). Then:
   - **Query coarsening:** If $u \preceq_{\mathcal{S}} v$ and $Q[q_v]$ is obtained from $Q[q_u] \in \mathcal{Q}^+(\mathcal{S})$ by replacing an occurrence of $q_u$ with $q_v$, then $\llbracket Q[q_u] \rrbracket_{\mathcal{S}}(\mathcal{E}) \subseteq \llbracket Q[q_v] \rrbracket_{\mathcal{S}}(\mathcal{E})$.
   - **Annotation specialization:** If $x' \preceq_{\mathcal{S}} x$ in sort-preserving structural tree subsumption, then for every $Q \in \mathcal{Q}^+(\mathcal{S})$, $x \models_{\mathcal{S}} Q \implies x' \models_{\mathcal{S}} Q$.

**Proof sketch.** This is an elementary structural induction derived from the HED syntax and grouping rules (mirroring positive-query monotonicity in Abiteboul–Hull–Vianu 1995, Chapter 4). Part 1 composes $\mathrm{LL}(1)$ parse-tree uniqueness, unique temporal-context reconstruction, canonical expansion equivalence, and permutation invariance of existential child quantifiers. Part 2 follows by induction on $Q \in \mathcal{Q}^+(\mathcal{S})$: for $q_v$, sort-preserving structural induction on $x' \preceq_{\mathcal{S}} x$ yields an atom $\tau' \preceq_{\mathcal{S}} \tau \preceq_{\mathcal{S}} v$ in $x'$; for $[Q_1 \wedge \dots \wedge Q_r]$, because `Group` can only be matched by `Group` under sort-preserving subsumption, any witness group $g$ in $x$ has a corresponding witness group $g'$ in $x'$ with $g' \preceq_{\mathcal{S}} g$, which satisfies $Q_1, \dots, Q_r$ by the induction hypothesis.

## Depends on

- [Group-scoped taxonomic query language over HED event streams](hed-event-query-language-and-semantics.md)
- [Canonical short-to-long expansion and Def-expand unfolding equivalence](canonical-tag-expansion-and-semantic-equivalence.md)
- [Uniqueness of active temporal context under HED temporal-scope rules](temporal-scope-well-bracketing-and-context-uniqueness.md)

## Proof depends on

- [Group-scoped taxonomic query language over HED event streams](hed-event-query-language-and-semantics.md)
- [LL(1) unambiguity and linear-time parsing of the HED grammar](hed-grammar-ll1-unambiguity.md)
- [Canonical short-to-long expansion and Def-expand unfolding equivalence](canonical-tag-expansion-and-semantic-equivalence.md)
- [Uniqueness of active temporal context under HED temporal-scope rules](temporal-scope-well-bracketing-and-context-uniqueness.md)

## Sources

- K. Robbins, D. Truong, A. Jones, I. Callanan and S. Makeig, "Building FAIR functionality: annotating events in time series data using Hierarchical Event Descriptors (HED)", *Neuroinformatics* 20 (2022), 463–481, Section 3, [doi:10.1007/s12021-021-09537-4](https://doi.org/10.1007/s12021-021-09537-4).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, Chapter 4 (Monotonicity of positive queries).
