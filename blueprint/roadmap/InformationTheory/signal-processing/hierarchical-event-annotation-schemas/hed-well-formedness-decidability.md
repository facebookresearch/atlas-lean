# Polynomial-time decidability of HED annotation well-formedness

Given a finite standard HED tree schema with linear-time unit-class validators and a finite non-recursive definition table, deciding whether a token string parses to a schema-well-formed HED annotation is decidable in polynomial time.

**Theorem.** Let $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$ be a finite standard HED tree schema whose unit-class predicates $\mathrm{val} \in \mathrm{Dom}_u$ are decidable in $O(|\mathrm{val}|)$ time, and let $\mathcal{D}$ be a finite non-recursive definition table of maximum body size $B_{\mathcal{D}} \ge 1$. Given a token string $w$ of total byte length $n$, deciding whether $w \in L(G_{\mathrm{HED}})$ and $\mathcal{S}, \mathcal{D} \vdash \operatorname{parse}(w)\;\mathsf{wf}$ is decidable in worst-case $O(|V| + |\mathcal{D}| + n\,B_{\mathcal{D}} \log(|V| + |\mathcal{D}| + n))$ time (and expected $O(|V| + |\mathcal{D}| + n\,B_{\mathcal{D}})$ time with hash-table indexing of canonical paths and sibling multisets).

**Proof sketch.** This is an elementary decidability and complexity consequence of the finite validation rules of HED Specification v3.3.0. First run the $O(n)$ $\mathrm{LL}(1)$ parser for $G_{\mathrm{HED}}$ to obtain the unique event tree $e$ (rejecting on syntax error). Next check top-level temporal-group structure (rule 5) and unfold each `Def/name` once via $\mathcal{D}$ (increasing tree size by at most a factor $B_{\mathcal{D}}$, since $\mathcal{D}$ is non-recursive). On the unfolded tree, validate every atomic tag against the precomputed canonical path and schema-node index (checking rules 1 and 2, including non-membership of extension components in $V$), count `unique` nodes (rule 3), and sort or hash canonicalized sibling expressions per group (rule 4). Every step is finite and deterministic, deciding well-formedness in the stated polynomial time.

## Depends on

- [Schema-relative well-formedness of HED annotation trees](hed-annotation-well-formedness-predicate.md)
- [LL(1) unambiguity and linear-time parsing of the HED grammar](hed-grammar-ll1-unambiguity.md)

## Proof depends on

- [Schema-relative well-formedness of HED annotation trees](hed-annotation-well-formedness-predicate.md)
- [LL(1) unambiguity and linear-time parsing of the HED grammar](hed-grammar-ll1-unambiguity.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Section 3.2, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Appendix B.1 (validation rules whose complexity is analyzed here), [Appendix_B.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/Appendix_B.md).
