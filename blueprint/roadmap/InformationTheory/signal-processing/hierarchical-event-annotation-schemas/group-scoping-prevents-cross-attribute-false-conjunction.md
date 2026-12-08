# Expressivity separation: group scoping prevents cross-attribute false conjunction

On a synthetic compound event `(Red, Circle), (Blue, Square)`, every flat bag-of-tags query fails to distinguish it from `(Red, Square), (Blue, Circle)`, whereas the group-scoped HED query `[Red ∧ Square]` separates the two exactly.

**Lemma (Group-scoping separation).** Let $\mathcal{S}$ be a standard HED tree schema containing distinct leaves $\mathsf{Red}, \mathsf{Blue}$ beneath $\mathsf{Color}$ and distinct leaves $\mathsf{Circle}, \mathsf{Square}$ beneath $\mathsf{Shape}$, with $\mathsf{Color}$ and $\mathsf{Shape}$ incomparable under $\preceq_{\mathcal{S}}$. Consider the two synthetic top-level event annotations:

$$
e = \mathrm{Event}\bigl(\mathrm{Group}(\mathrm{Atom}(\mathsf{Red}), \mathrm{Atom}(\mathsf{Circle})),\; \mathrm{Group}(\mathrm{Atom}(\mathsf{Blue}), \mathrm{Atom}(\mathsf{Square}))\bigr),
$$

$$
e' = \mathrm{Event}\bigl(\mathrm{Group}(\mathrm{Atom}(\mathsf{Red}), \mathrm{Atom}(\mathsf{Square})),\; \mathrm{Group}(\mathrm{Atom}(\mathsf{Blue}), \mathrm{Atom}(\mathsf{Circle}))\bigr).
$$

Then under the exact semantics of $\mathcal{Q}(\mathcal{S})$:

1. **Flat bag-of-tags indistinguishability:** $e$ and $e'$ contain the exact same multiset of atomic tags $\{\mathsf{Red}, \mathsf{Blue}, \mathsf{Circle}, \mathsf{Square}\}$, so every flat Boolean combination of atomic queries $q_v$ (without group scoping) evaluates identically on $e$ and $e'$; in particular, $e \models_{\mathcal{S}} q_{\mathsf{Red}} \wedge q_{\mathsf{Square}}$.

2. **Group-scoped separation:** For the group-scoped query $Q = [q_{\mathsf{Red}} \wedge q_{\mathsf{Square}}]$,

$$
e \not\models_{\mathcal{S}} [q_{\mathsf{Red}} \wedge q_{\mathsf{Square}}], \qquad e' \models_{\mathcal{S}} [q_{\mathsf{Red}} \wedge q_{\mathsf{Square}}], \qquad e \models_{\mathcal{S}} [q_{\mathsf{Red}} \wedge q_{\mathsf{Circle}}].
$$

Hence group-scoped HED queries are strictly more expressive than flat tag-bag queries.

**Proof sketch.** This is a direct finite witness derived from the parenthesized grouping rule of Robbins et al. (2021, Section 2.3). Because the four leaves are pairwise incomparable in the tree schema, no leaf is subsumed by another. The only parenthesized `Group` nodes inside $e$ are $g_1 = \mathrm{Group}(\mathrm{Atom}(\mathsf{Red}), \mathrm{Atom}(\mathsf{Circle}))$ (which fails $q_{\mathsf{Square}}$) and $g_2 = \mathrm{Group}(\mathrm{Atom}(\mathsf{Blue}), \mathrm{Atom}(\mathsf{Square}))$ (which fails $q_{\mathsf{Red}}$); the root $\mathrm{Event}$ node is not a `Group` node, so $e \not\models_{\mathcal{S}} Q$. Conversely, the first group of $e'$ satisfies both $q_{\mathsf{Red}}$ and $q_{\mathsf{Square}}$.

## Depends on

- [Group-scoped taxonomic query language over HED event streams](hed-event-query-language-and-semantics.md)

## Proof depends on

- [Group-scoped taxonomic query language over HED event streams](hed-event-query-language-and-semantics.md)
- [Unambiguous query semantics and monotonicity of positive HED queries](hed-query-unambiguity-and-taxonomic-monotonicity.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Section 2.3 (role of parentheses in binding attributes), [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- K. Robbins, D. Truong, A. Jones, I. Callanan and S. Makeig, "Building FAIR functionality: annotating events in time series data using Hierarchical Event Descriptors (HED)", *Neuroinformatics* 20 (2022), 463–481, Section 3.1, [doi:10.1007/s12021-021-09537-4](https://doi.org/10.1007/s12021-021-09537-4).
