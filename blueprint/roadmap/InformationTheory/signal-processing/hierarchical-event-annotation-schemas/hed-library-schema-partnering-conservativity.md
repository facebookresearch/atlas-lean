# Conservative extension of HED base schemas by partnered library schemas

Partnering a standard HED base schema with a disjoint-label domain library schema attached at rooted extension points yields a valid merged tree schema that conservatively preserves base subsumption and well-formedness for collision-free base expressions.

**Theorem (Conservative library partnering).** Let $\mathcal{S}_0 = (V_0, E_0, \rho, \mathrm{Attr}_0, \mathrm{Unit}_0)$ be a finite standard HED tree schema and let $\mathcal{S}_1 = (V_1, E_1, \dots)$ be a partnered domain library schema attached to $\mathcal{S}_0$ at designated base nodes $r_1, \dots, r_k \in V_0$ (`rooted` attributes; HED Specification v3.3.0, Section 7.3) such that the newly introduced library nodes $V_{\mathrm{new}} = V_1 \setminus V_0$ are pairwise distinct and disjoint from $V_0$, no edge of $E_1$ enters any node of $V_0$, every node of $V_{\mathrm{new}}$ has in-degree $1$ in the union graph, and attribute flags on $V_0$ are unchanged. Then the merged schema $\mathcal{S}_0 \oplus \mathcal{S}_1$ is again a valid standard HED tree schema, and:

1. **Subsumption conservativity:** For all base terms $u, v \in V_0$, $u \preceq_{\mathcal{S}_0 \oplus \mathcal{S}_1} v \iff u \preceq_{\mathcal{S}_0} v$.

2. **Expression and query conservativity:** For every base-vocabulary expression $e$ containing no user extension term whose label collides with a newly added library node in $V_{\mathrm{new}}$ (preserving `TAG_EXTENSION_INVALID`) and every query $Q \in \mathcal{Q}(\mathcal{S}_0)$, well-formedness and query satisfaction over $\mathcal{S}_0 \oplus \mathcal{S}_1$ coincide identically with those over $\mathcal{S}_0$.

## Depends on

- [Unique canonical paths and short-to-long bijection in HED tree schemas](hed-schema-acyclicity-and-unique-canonical-paths.md)
- [Partial-order properties and polynomial-time decidability of DAG subsumption](dag-taxonomy-subsumption-partial-order-and-decidability.md)

## Proof depends on

- [Unique canonical paths and short-to-long bijection in HED tree schemas](hed-schema-acyclicity-and-unique-canonical-paths.md)
- [Partial-order properties and polynomial-time decidability of DAG subsumption](dag-taxonomy-subsumption-partial-order-and-decidability.md)

## Expansion

Break into three sub-lemmas: (1) graph-union acyclicity and unique-in-degree preservation when attaching disjoint rooted subtrees with no edges entering $V_0$; (2) path-isolation lemma showing no directed path between nodes of $V_0$ can visit $V_{\mathrm{new}}$, proving subsumption conservativity (paralleling conservative extensions of lightweight ontologies in Lutz–Wolter 2010); (3) preservation of `TAG_EXTENSION_INVALID`, attribute inheritance, and namespace-prefixed multi-library partnering (HED Specification v3.3.0, Sections 7.3–7.4).

## Sources

- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Chapter 7 (Sections 7.3–7.4, Partnered schemas and design rules), [07_Library_schemas.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/07_Library_schemas.md).
- C. Lutz and F. Wolter, "Deciding inseparability and conservative extensions in the description logic EL", *Journal of Symbolic Computation* 45(2) (2010), 194–228, [doi:10.1016/j.jsc.2008.10.007](https://doi.org/10.1016/j.jsc.2008.10.007).
