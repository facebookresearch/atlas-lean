# Unique canonical paths and short-to-long bijection in HED tree schemas

In any finite standard HED tree schema with globally unique short-form node names, every schema term determines a unique root-to-node canonical long-form path, making short-form to long-form expansion a linear-time bijection.

**Theorem.** Let $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$ be a finite standard HED tree schema: $(V, E)$ is a finite directed acyclic graph with root $\rho$ of in-degree $0$, every $v \in V \setminus \{\rho\}$ has in-degree $1$, and every $v \in V$ is reachable from $\rho$. Let $\Pi(\mathcal{S})$ be the set of simple directed paths in $(V, E)$ starting at $\rho$. Then:

1. **Unique canonical path:** For every node $v \in V$, there exists a unique directed path $\pi(v) = (v_0, v_1, \dots, v_k) \in \Pi(\mathcal{S})$ with $v_0 = \rho$ and $v_k = v$ (the **canonical long-form path** of $v$).

2. **Bijection and linear-time expansion:** The map $\pi : V \to \Pi(\mathcal{S})$ is a bijection whose inverse maps any canonical path $(v_0, \dots, v_k)$ to its terminal short-form node $v_k$. Precomputing the parent/path table takes $O(|V|)$ graph-traversal steps along a topological ordering of $(V, E)$.

**Proof sketch.** This is an elementary rooted-tree property derived from the schema rules of HED Specification v3.3.0 Section 3.2.2. Acyclicity guarantees a topological order of $(V, E)$ with $\rho$ minimal. Existence of a root-to-$v$ path holds by reachability. Uniqueness follows by well-founded induction along the topological order: for $v = \rho$, in-degree $0$ leaves only $(\rho)$; for $v \ne \rho$, its unique parent $p(v)$ precedes $v$ and has unique path $\pi(p(v))$, forcing $\pi(v) = \pi(p(v)) \cdot v$. Injectivity holds because $\operatorname{last}(\pi(v)) = v$, and surjectivity holds by induction on path length.

## Depends on

- [Formal Hierarchical Event Descriptor (HED) taxonomy schema](hed-taxonomy-schema-dag.md)

## Proof depends on

- [Formal Hierarchical Event Descriptor (HED) taxonomy schema](hed-taxonomy-schema-dag.md)
- [Exists topological Order](../../../ComputerScience/graph-algorithms/traversal-and-connectivity/dag-supported-coefficient-matrices-of-linear-str/exists-topological-order.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Section 2.2, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Section 3.2.2 (Tag forms), [03_HED_formats.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md).
