# Bourque distance

This page defines a distance between labeled trees, such as tumour mutation trees, whose label sets need not be the same. It corrects the Robinson–Foulds distance by crediting the edges that would induce the same split once the labels unique to one tree are ignored.

A **labeled tree** $S$ is a tree whose every node $v$ carries a nonempty set $\ell(v)$ of labels, different nodes carrying disjoint sets, and $L(S) = \bigcup_{v} \ell(v)$ is its label set. Each edge $e = (u, v)$ of $S$ induces the bipartition $P(e) = \{L(u), L(v)\}$ of $L(S)$, where $L(u)$ is the set of labels of the nodes nearer to $u$ than to $v$, and $L(v)$ the set of labels of the nodes nearer to $v$; $\mathcal{P}(S)$ is the set of these bipartitions.

For labeled trees $S$ and $T$, let $C = L(S) \cap L(T)$ be their common labels. A bipartition $\{X, L(S) \setminus X\}$ in $\mathcal{P}(S)$ is **similar** to a bipartition $\{C', C''\}$ of $C$, written $\sim$, if $\{X \cap C, (L(S) \setminus X) \cap C\} = \{C', C''\}$, and likewise for $T$. Let $\mathbb{P} = \{\{C', C \setminus C'\} : \emptyset \ne C' \subsetneq C\}$ be the set of nontrivial bipartitions of $C$, and for $P \in \mathbb{P}$ let

$$Q_S(P) = \{Q \in \mathcal{P}(S) : Q \sim P\}, \qquad Q_T(P) = \{Q \in \mathcal{P}(T) : Q \sim P\}.$$

**Definition.** The **Bourque distance** between $S$ and $T$ is

$$B(S, T) = |\mathcal{P}(S) \cup \mathcal{P}(T)| - \sum_{P \in \mathbb{P}} \min\big(|Q_S(P)|, |Q_T(P)|\big).$$

The source states the definition for $C \ne \emptyset$; for $C = \emptyset$ the sum is empty and the formula gives $B(S,T) = |\mathcal{P}(S) \cup \mathcal{P}(T)|$, the value its Proposition 4(ii) and the proof of Proposition 6 use.

## Depends on

- [Generalized NNI distance on node-labeled trees](../gnni-dist-rf-bounds.md)

## Proof depends on

None; this is a definition.

## Remarks

**The source's claims beyond the statement above.** For rooted labeled trees, the edge entering a non-root node $u$ induces the ordered bipartition $(L_T(u), L(T) \setminus L_T(u))$, where $L_T(u)$ is the set of labels of $u$ and its descendants, and the similarity of edge-induced partitions is generalized to these ordered bipartitions; ordered bipartitions are useful when comparing two rooted trees with different roots. (Jahn, Beerenwinkel and Zhang 2021, section "The RF and Bourque distances for mutation trees", Definition 5 and the discussion after Proposition 8)

## Sources

- K. Jahn, N. Beerenwinkel and L. Zhang, "The Bourque distances for mutation trees of cancers", Algorithms for Molecular Biology 16 (2021), section "Concepts and notation" (labeled trees), section "Bourque distances" and Definition 2, <https://doi.org/10.1186/s13015-021-00188-3>, PMCID: PMC8193869.
