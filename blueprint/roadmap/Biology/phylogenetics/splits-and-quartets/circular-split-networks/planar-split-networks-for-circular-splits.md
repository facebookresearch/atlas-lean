# Planar split networks for circular splits

This page is about how a circular weighted split system, the output of the first two stages of NeighborNet, can be shown as a network whose edges represent the splits.

**Setting.** Let $X$ be a set of $n$ taxa. A split $A|B$ is a bipartition of $X$ into non-empty parts. A split system $\mathcal S$ is **circular** if there is an ordering $\theta = (x_1, \dots, x_n)$ such that, for every split, the part not containing $x_1$ is a contiguous interval of $\theta$. It is weighted when each split $S$ has a non-negative weight $\lambda_S$. A **split network** for $\mathcal S$ is a graph that contains the taxa as nodes. In it, each split $A|B$ is represented by a set of edges, and deleting those edges leaves exactly two connected components, one containing the taxa $A$ and the other containing $B$. Such a network is **planar with the taxa on its outer boundary** if it can be drawn in the plane with no two edges crossing and all taxa on the perimeter of the drawing. The order in which the taxa appear as one goes around the perimeter is the order of the drawing.

**Theorem.** A circular weighted split system can be drawn as a planar split network with the taxa on its outer boundary in the order $\theta$.

## Expansion

The third stage of NeighborNet draws the planar network from the weighted splits.

## Sources

- D. Bryant, D. H. Huson, "NeighborNet: improved algorithms and implementation", Frontiers in Bioinformatics 3:1178600 (2023), Theorem 5 (Section 5.2), <https://doi.org/10.3389/fbinf.2023.1178600>, PMCID PMC10548196.
