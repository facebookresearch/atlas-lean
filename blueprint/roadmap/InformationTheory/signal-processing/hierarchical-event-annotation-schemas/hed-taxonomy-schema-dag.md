# Formal Hierarchical Event Descriptor (HED) taxonomy schema

A formal Hierarchical Event Descriptor (HED) schema packages a finite acyclic is-a concept hierarchy with globally unique short-form node names, per-node validation attributes, and typed unit-class value domains.

In the formalization, $V$ and $U$ are finite types, short-form names are represented by `String`, and finite value strings over an arbitrary alphabet `ValueSymbol` are represented by `List ValueSymbol`. A Boolean parameter `standardTree` selects the general taxonomy conditions when false and the standard-tree refinement when true. The wanted declaration specifies a type $T$ together with the equality identifying $T$ with the subtype of taxonomy data satisfying the selected defining conditions; it does not require an inhabitant of that schema type.

**Definition.** Fix a finite set of schema attribute flags $\mathcal{A} = \{\mathsf{takesValue}, \mathsf{extensionAllowed}, \mathsf{unique}, \mathsf{requireChild}, \mathsf{reserved}, \mathsf{topLevelTagGroup}\}$ and a finite family of decidable unit-class value predicates $\{\mathrm{Dom}_u\}_{u \in U}$ ($\mathrm{Dom}_u \subseteq \Sigma_{\mathrm{val}}^*$). A **formal HED taxonomy schema** is a tuple $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$ where:

1. $(V, E)$ is a finite directed acyclic graph (DAG) with a distinguished root $\rho \in V$ (in-degree $0$) such that every node $v \in V$ is reachable from $\rho$ along parent-to-child specialization edges $(p, c) \in E$ (the inverse relation $(c, p)$ being the `is-a` relation);

2. each node $v \in V$ carries a globally unique short-form name (HED Specification v3.3.0, Section 3.1.3.1, matching standard schema 8.3.0);

3. $\mathrm{Attr} : V \to \mathcal{P}(\mathcal{A})$ assigns validation attributes to each node, and $\mathrm{Unit} : V_{\mathrm{val}} \to U$ assigns a unit-class domain to each value-taking placeholder node $v \in V_{\mathrm{val}} = \{v \in V : \mathsf{takesValue} \in \mathrm{Attr}(v)\}$.

A **standard HED tree schema** further requires that every non-root node $v \in V \setminus \{\rho\}$ has in-degree exactly $1$ in $(V, E)$ (making $(V, E)$ a finite rooted tree).

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Section 2, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- N. Bigdely-Shamlo, J. Cockfield, S. Makeig, T. Rognon, C. La Valle, M. Miyakoshi and K. A. Robbins, "Hierarchical Event Descriptors (HED): semi-structured tagging for real-world events in large-scale EEG", *Frontiers in Neuroinformatics* 10 (2016), 14, [doi:10.3389/fninf.2016.00014](https://doi.org/10.3389/fninf.2016.00014).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`, matching standard schema 8.x), Sections 3.1.2, 3.1.3.1, and 3.2.1, [03_HED_formats.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md), and Section 8.2, [08_HED_ontology.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/08_HED_ontology.md).
