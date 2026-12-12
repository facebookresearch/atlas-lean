# Zhang: completeness of the FCI orientation rules for partial ancestral graphs

Given an exact independence oracle for an observed law faithful to a maximal ancestral graph, the FCI algorithm with Zhang's orientation rules outputs the maximally informative partial ancestral graph.

**Theorem (Zhang).** Let $\mathcal M$ be a maximal ancestral graph over observed variables $O$, and let $P$ be a law on $O$ that is Markov and faithful to $\mathcal M$: for disjoint $A,B,C\subseteq O$, $X_A\perp\!\!\!\perp X_B\mid X_C$ under $P$ iff $A$ and $B$ are m-separated by $C$ in $\mathcal M$. (When $\mathcal M=D[^{L}_{S}]$ comes from a DAG $D$ with latent variables $L$ and selection variables $S$, faithfulness is assumed for the selected observed law $P(x_O\mid S=s)$ itself; faithfulness of the full joint law over $O\cup L\cup S$ does not imply it.) Run FCI with the exact independence oracle of $P$: estimate the skeleton using possible-d-separating sets, mark unshielded colliders, and apply orientation rules R1–R10 until none applies. The resulting partial ancestral graph $\mathcal P$ has the skeleton of $\mathcal M$, and for every edge mark: an arrowhead or tail in $\mathcal P$ appears at that position in every MAG Markov equivalent to $\mathcal M$, and a circle in $\mathcal P$ is an arrowhead in some equivalent MAG and a tail in another. Thus $\mathcal P$ is the maximally informative representative of the equivalence class.

## Expansion

Soundness of each rule follows from the ancestral constraints of MAGs. Completeness shows that when no rule applies, the circle component of $\mathcal P$ is chordal and admits, for any circle mark, MAGs in the class with both marks, using arrowhead completeness and the tail rules R5–R10 for selection bias. A good expansion adds pages for partial ancestral graphs, possible-d-separating sets, the ten rules and the chordality lemma for circle components.

## Depends on

- [Skeleton theorem under faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-law-oracle-of-faithful.md)
- [Faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)
- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)

## Proof depends on

- [Skeleton theorem under faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-law-oracle-of-faithful.md)
- [Faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)
- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [Under faithfulness the PC algorithm returns the CPDAG of the true DAG](pc-algorithm-returns-the-cpdag-under-faithfulness.md)

## Sources

- J. Zhang, *On the completeness of orientation rules for causal discovery in the presence of latent confounders and selection bias*, Artificial Intelligence 172(16-17):1873-1896, 2008. Section 4 (completeness theorem). <https://doi.org/10.1016/j.artint.2008.08.001>
