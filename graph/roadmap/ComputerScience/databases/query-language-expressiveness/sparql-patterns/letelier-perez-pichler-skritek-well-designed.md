# Letelier-Perez-Pichler-Skritek: static analysis of well-designed SPARQL

Well-designed SPARQL patterns built from AND and OPTIONAL are represented by well-designed pattern trees; for such patterns, subsumption (every answer of one extends to an answer of the other) is Pi2p-complete, while equivalence is NP-complete.

**Theorem (Letelier, Pérez, Pichler and Skritek, 2013).** Consider SPARQL graph patterns built from triple patterns with AND and OPT (no FILTER, no UNION), evaluated over RDF graphs $G$ under the set semantics of Pérez, Arenas and Gutierrez, so that $\llbracket P \rrbracket_G$ is a finite set of partial mappings from variables to IRIs. A pattern is *well-designed* if for every subpattern $P' = (P_1\ \mathrm{OPT}\ P_2)$ and every variable $?x$ occurring in $P_2$ and also outside $P'$, the variable $?x$ occurs in $P_1$. Two mappings $\mu, \mu'$ satisfy $\mu \preceq \mu'$ if $\mathrm{dom}(\mu) \subseteq \mathrm{dom}(\mu')$ and $\mu'$ agrees with $\mu$ on $\mathrm{dom}(\mu)$. For patterns $P_1, P_2$:

- $P_1$ is *subsumed* by $P_2$, written $P_1 \sqsubseteq P_2$, if for every RDF graph $G$ and every $\mu \in \llbracket P_1 \rrbracket_G$ there is $\mu' \in \llbracket P_2 \rrbracket_G$ with $\mu \preceq \mu'$;
- $P_1$ and $P_2$ are *equivalent* if $\llbracket P_1 \rrbracket_G = \llbracket P_2 \rrbracket_G$ for every RDF graph $G$.

Subsumption is strictly weaker than inclusion of answer sets: $P_1 = (?x, a, b)$ and $P_2 = ((?x, a, b)\ \mathrm{OPT}\ (?x, c, ?y))$ satisfy $P_1 \sqsubseteq P_2$ while on $G = \{(1, a, b), (1, c, 2)\}$ the answer $\{?x \mapsto 1\}$ of $P_1$ is not an answer of $P_2$, whose only answer is $\{?x \mapsto 1, ?y \mapsto 2\}$. Then:

1. every well-designed AND/OPT pattern can be translated in polynomial time into an equivalent well-designed pattern tree, a rooted tree whose nodes are labelled by sets of triple patterns such that for every variable the nodes mentioning it form a connected subtree, the tree denoting the nesting of each node's children as OPTIONAL extensions of its label;
2. the problem of deciding, for well-designed AND/OPT patterns $P_1, P_2$, whether $P_1 \sqsubseteq P_2$ is $\Pi_2^p$-complete;
3. the problem of deciding whether two well-designed AND/OPT patterns are equivalent is $\mathsf{NP}$-complete.

## Expansion

For a well-designed pattern tree $T$, the answers on $G$ are characterized through subtrees $T'$ containing the root: $\mu \in \llbracket T \rrbracket_G$ iff for some such $T'$, $\mu$ is a homomorphism from the triple patterns of $T'$ into $G$ with domain exactly the variables of $T'$, and no child node of $T'$ outside $T'$ has its triple patterns mapped into $G$ by an extension of $\mu$. Subsumption then becomes: for every subtree $T_1'$ of $T_1$ and every homomorphism of it, some subtree of $T_2$ admits a homomorphism extending the same values; quantifying over subtrees and homomorphisms of the canonical database of $T_1'$ gives a $\forall\exists$ condition, hence $\Pi_2^p$, and hardness reduces from $\forall\exists$ quantified Boolean formulas. Equivalence is easier because equivalent well-designed trees in a suitable non-redundant normal form are isomorphic up to equivalence of the labels of corresponding nodes, which is checked by homomorphism tests between conjunctive queries, an $\mathsf{NP}$ condition, with $\mathsf{NP}$-hardness inherited from conjunctive query equivalence.

Key unstated prerequisites needed before this node is ready for formalization:

- The set semantics of AND and OPT, compatibility of mappings and the relation $\mu \preceq \mu'$.
- Well-designed pattern trees and the characterization of their answers by root subtrees and homomorphisms.
- Homomorphism tests between conjunctive queries ($\mathsf{NP}$-complete) and $\forall\exists$ quantified Boolean formulas ($\Pi_2^p$-complete).

## Depends on

- [Perez-Arenas-Gutierrez: semantics and complexity of SPARQL](perez-arenas-gutierrez-sparql-semantics.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [Perez-Arenas-Gutierrez: semantics and complexity of SPARQL](perez-arenas-gutierrez-sparql-semantics.md)
- [Chandra-Merlin containment criterion](../../conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/contained-iff-hom.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Sources

- A. Letelier, J. Pérez, R. Pichler and S. Skritek, "Static analysis and optimization of semantic web queries", ACM Transactions on Database Systems 38(4) (2013), Article 25, [doi:10.1145/2500130](https://doi.org/10.1145/2500130) (Section 4: pattern trees, subsumption and equivalence of well-designed patterns).
