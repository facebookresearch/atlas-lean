# Miklau-Suciu: containment of XPath with child, descendant, wildcard and filters is coNP-complete

Containment of tree-pattern queries that combine branching, label wildcards and the descendant axis is coNP-complete over trees with labels from an infinite alphabet, whereas each fragment combining only two of these three features has polynomial-time containment.

**Theorem (Miklau and Suciu, 2004).** Fix an infinite alphabet $\Sigma$ of labels. A *tree pattern* in $\mathrm{XP}(/, //, [\,], *)$ is a finite tree whose nodes are labelled by letters of $\Sigma$ or by the wildcard $*$, whose edges are of type child ($/$) or descendant ($//$), and which has a distinguished output node. An *embedding* of a pattern $p$ into a finite $\Sigma$-labelled tree $T$ is a map from the nodes of $p$ to the nodes of $T$ that sends the pattern root to the root of $T$, preserves letter labels (wildcard nodes may map to nodes with any label), maps child edges to child edges and descendant edges to pairs (ancestor, proper descendant). The answer $p(T)$ is the set of images of the output node under all embeddings, and $p$ is *contained* in $q$ if $p(T) \subseteq q(T)$ for every finite $\Sigma$-labelled tree $T$. Then:

1. containment of patterns in $\mathrm{XP}(/, //, [\,], *)$ is $\mathsf{coNP}$-complete, and so is equivalence;
2. for each of the fragments $\mathrm{XP}(/, //, [\,])$ (no wildcard), $\mathrm{XP}(/, [\,], *)$ (no descendant edges) and $\mathrm{XP}(/, //, *)$ (no branching, i.e. linear patterns), containment is decidable in polynomial time.

## Expansion

For the upper bound in item 1, let $w$ be the length of the longest chain of wildcard nodes connected by child edges in $q$ and $z$ a label occurring in neither pattern, which exists because $\Sigma$ is infinite. A *canonical model* of $p$ replaces each wildcard of $p$ by $z$ and each descendant edge by a chain of between $0$ and $w + 1$ intermediate nodes labelled $z$; one proves that $p \not\subseteq q$ iff $q$ fails to select the image of the output node in some canonical model of $p$. A canonical model has polynomial size and can be guessed, and evaluating $q$ on it is polynomial, which gives $\mathsf{coNP}$; $\mathsf{coNP}$-hardness is shown in the paper by a reduction from a $\mathsf{coNP}$-complete propositional problem that uses descendant edges and wildcards to let $q$ match the canonical models in many ways. In the two-feature fragments, containment holds iff there is a homomorphism from $q$ to $p$ preserving root and output node (for $\mathrm{XP}(/, //, [\,])$ and $\mathrm{XP}(/, [\,], *)$), or is decided by an automaton construction for linear patterns, all in polynomial time.

Key unstated prerequisites needed before this node is ready for formalization:

- Tree patterns, embeddings that preserve root and output node, and pattern homomorphisms.
- Canonical models of patterns with bounded descendant chains and a fresh label, available because the alphabet is infinite.
- The $\mathsf{coNP}$-hardness reduction and the polynomial algorithms for the two-feature fragments.

## Depends on

- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Containment, equivalence and homomorphisms of conjunctive queries](../../conjunctive-queries/cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- G. Miklau and D. Suciu, "Containment and equivalence for a fragment of XPath", Journal of the ACM 51(1) (2004), pp. 2–45, [doi:10.1145/962446.962448](https://doi.org/10.1145/962446.962448) (coNP-completeness of containment for XP(/,//,[],*) and the polynomial cases, stated in the abstract).
