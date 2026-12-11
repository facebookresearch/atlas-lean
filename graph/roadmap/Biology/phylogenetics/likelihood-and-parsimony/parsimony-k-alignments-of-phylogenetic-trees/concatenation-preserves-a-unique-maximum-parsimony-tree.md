# Concatenation preserves a unique maximum parsimony tree

**Statement.** Let $X$ be a finite taxon set, and let $A$ and $B$ be alignments (finite sets of characters on $X$) that are character-disjoint (no character lies in both), with concatenation $A.B$ (their union as character sets). For a binary phylogenetic $X$-tree $T$ write $l(A,T)=\sum_{f \in A} l(f,T)$ for the parsimony score. Suppose $T$ is a maximum parsimony tree of both $A$ and $B$, and is the *unique* maximum parsimony tree of at least one of them. Then $T$ is the unique maximum parsimony tree of $A.B$.

## Remarks

The source's claims beyond the statement above. Fischer (arXiv:1808.07098) considers only binary characters ("In this manuscript, we will only be concerned with *binary characters*", Section 2.1) and states (Section 3, Lemma 2): "Let $T$ be a binary phylogenetic $X$-tree such that $T$ is a maximum parsimony tree of alignments $A$ and $B$ and for one of them even unique with this property. Then, $T$ is also the unique maximum parsimony tree of the concatenated alignment $A.B$." Section 3, Corollary 2: "Let $T$ be a binary phylogenetic $X$-tree with $|X|\geq 9$. Then, $T$ is the unique maximum parsimony tree for the alignments $A_{0}.A_{1}(T)$, $A_{0}.A_{2}(T)$, $A_{1}(T).A_{2}(T)$ and $A_{0}.A_{1}(T).A_{2}(T)$."

## Sources

- Mareike Fischer, "On the uniqueness of the maximum parsimony tree for data with up to two substitutions: An extension of the classic Buneman theorem in phylogenetics", Molecular Phylogenetics and Evolution 137 (2019), 127–137, <https://doi.org/10.1016/j.ympev.2019.03.013>. Published version of arXiv:1808.07098, cited next; locators there refer to the arXiv version.
- Mareike Fischer, "On the uniqueness of the maximum parsimony tree for data with up to two substitutions: an extension of the classic Buneman theorem in phylogenetics", arXiv:1808.07098 (2018), Section 2.2 (Theorems 1 and 2, Corollary 1, Lemma 1, Conjecture 1) and Section 3 (Theorem 3, Proposition 1, Lemma 2, Corollary 2), <https://doi.org/10.48550/arXiv.1808.07098>.
