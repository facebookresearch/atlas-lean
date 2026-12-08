# Partial-order properties and polynomial-time decidability of DAG subsumption

Acyclicity of a finite taxonomy schema makes atomic subsumption a partial order decidable in linear graph time, while structural tree subsumption is a sibling-order-invariant preorder decidable in polynomial time by bottom-up dynamic programming.

**Theorem.** Let $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$ be a finite DAG taxonomy schema.

1. **Partial order on schema nodes and preorder on trees:** The atomic subsumption relation $\preceq_{\mathcal{S}}$ on $V$ is a partial order (reflexive, antisymmetric, and transitive). Its structural lifting to $\mathcal{I}_{\mathrm{HED}}$ and $\mathcal{T}_{\mathrm{HED}}$ is a reflexive, transitive preorder invariant under permuting or duplicating sibling elements inside any group or event.

2. **Polynomial-time decidability:**
   - For any $u, v \in V$, deciding $u \preceq_{\mathcal{S}} v$ is decidable in $O(|V| + |E|)$ time via graph reachability (and $O(1)$ after $O(|V|(|V| + |E|))$ transitive-closure precomputation).
   - For any two finite HED trees $e_1, e_2$ of node sizes $m_1, m_2$, deciding $e_1 \preceq_{\mathcal{S}} e_2$ is decidable in $O(m_1 m_2 (|V| + |E|))$ time (and $O(m_1 m_2)$ time with a precomputed reachability matrix).

3. **Description-logic embedding:** Encoding each `is-a` edge $(u, v) \in E^{-1}$ as an acyclic concept inclusion $A_u \sqsubseteq A_v$ in the description logic $\mathcal{EL}$ (or $\mathcal{ALC}$) yields $u \preceq_{\mathcal{S}} v$ if and only if the resulting TBox entails $A_u \sqsubseteq A_v$.

**Proof sketch.** Reflexivity and transitivity of atomic subsumption hold by definition of reflexive-transitive closure; if $u \preceq_{\mathcal{S}} v$ and $v \preceq_{\mathcal{S}} u$ with $u \ne v$, concatenating the directed paths forms a cycle, contradicting acyclicity of $(V, E)$. Structural induction lifts reflexivity, transitivity, and sibling-order invariance to trees. Memoizing $M(s_1, s_2) = [s_1 \preceq_{\mathcal{S}} s_2]$ bottom-up over all pairs of subtrees $(s_1, s_2)$ of $(e_1, e_2)$ evaluates each $\forall j\,\exists i$ check in time proportional to the product of the two child counts, summing to $O(m_1 m_2)$ atomic comparisons across the tree pair. Part 3 is the standard atomic-TBox subsumption characterization in Baader et al. (2007, Chapter 2).

## Depends on

- [Taxonomic subsumption on DAG ontologies and HED syntax trees](dag-taxonomy-subsumption-preorder.md)
- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)

## Proof depends on

- [Taxonomic subsumption on DAG ontologies and HED syntax trees](dag-taxonomy-subsumption-preorder.md)
- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)
- [Exists topological Order](../../../ComputerScience/graph-algorithms/traversal-and-connectivity/dag-supported-coefficient-matrices-of-linear-str/exists-topological-order.md)
- [Decidability of ALC concept satisfiability](../../../Logic/modal-logic/description-logics/decidability-of-alc-concept-satisfiability.md)

## Sources

- F. Baader, D. Calvanese, D. L. McGuinness, D. Nardi and P. F. Patel-Schneider (eds.), *The Description Logic Handbook*, 2nd ed., Cambridge University Press, 2007, Chapter 2 and Chapter 3, [doi:10.1017/CBO9780511711787](https://doi.org/10.1017/CBO9780511711787).
- F. Baader, S. Brandt and C. Lutz, "Pushing the EL envelope", *Proceedings of the 19th International Joint Conference on Artificial Intelligence (IJCAI)*, 2005, 364–369.
