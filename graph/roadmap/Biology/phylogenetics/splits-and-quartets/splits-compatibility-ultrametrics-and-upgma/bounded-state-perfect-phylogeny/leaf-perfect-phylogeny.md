# Perfect phylogeny by disjoint state subtrees

Let $X$ be a finite set of taxa and $T$ an unrooted phylogenetic tree on $X$: its leaves are in bijection with $X$ and every other vertex has degree at least three. A character on $X$ partitions $X$ into its nonempty state classes. For a positive integer $r$, an $r$-state character has at most $r$ classes.

For a state class $A$, let $T[A]$ be the smallest subtree of $T$ containing all leaves labelled by elements of $A$, using just the leaf for a singleton. A tree $T$ is a **perfect phylogeny** for a collection of characters if for each character and each pair of distinct classes $A,B$ of that character,

$$
V(T[A]) \cap V(T[B]) = \varnothing,
$$

where $V$ denotes the vertex set. The condition imposes no comparison between classes of different characters. It is vacuous for a one-class character or an empty collection. A collection is compatible if such a tree exists.

## Depends on

- [Unrooted phylogenetic tree](../../../likelihood-and-parsimony/models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/unrooted-phylo-tree.md)

## Proof depends on

None.

## Sources

- B. Shutters, S. Vakati and D. Fernández-Baca, [*Incompatible quartets, triplets, and characters*](https://europepmc.org/articles/PMC3694002), Algorithms for Molecular Biology 8 (2013), article 11, Background, opening paragraph, and Preliminaries, “Unrooted phylogenetic trees” and “Multi-state characters”, first paragraph of each.
