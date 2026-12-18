# The size-change decision problem for graph sets

An instance lists the control points, their finite sets of variables and the transitions of a finite directed multigraph. Parallel transitions and loops are allowed. For a transition $c$ from $f$ to $g$, the input gives a size-change graph $G_c$ from the variables of $f$ to those of $g$. For each source and target pair there is at most one arc. A strict arc means that the target value is smaller than the source value, a weak arc that it is no larger. Missing arcs impose no condition.

An infinite multipath consists of the graphs on an infinite walk starting at any control point. Its layers are successive copies of the variable sets along the walk. A thread starts at a variable in any layer and follows arcs to successive layers, each arc starting where the preceding one ended.

The answer is yes if and only if every infinite multipath has an infinite thread with infinitely many strict arcs. The universal condition is vacuous if there is no infinite walk. Variable sets and arc sets may be empty.

As a decision problem on lists of Booleans, an instance is written by numbering the control points, the variables of each point and the transitions in binary, and listing, for each transition, its source and target points and each of its arcs with its two variables and its label. A list of Booleans that encodes no instance is a no-instance.

## Depends on

- [Directed multigraph](../../../../Biology/bioinformatics/walks-and-path-covers-in-assembly-graphs/omnitigs-and-safe-walks-in-genome-assembly/multigraph.md)
- [Size-change graphs and size-change termination](size-change-graphs.md)

## Sources

- A. M. Ben-Amram, [*Size-Change Termination, Monotonicity Constraints and Ranking Functions*](https://arxiv.org/pdf/1005.0253v5), Logical Methods in Computer Science 6(3:2), 2010, corrected edition, §2.1, Definitions 2.1, 2.2 and 2.4 (pp. 4–6), and §3.1, Definitions 3.1–3.3 (pp. 8–9).
- S. Fogarty and M. Y. Vardi, [*Büchi Complementation and Size-Change Termination*](https://arxiv.org/pdf/1110.6183v3), Logical Methods in Computer Science 8(1:13), 2012, §2.3, Definition 2.10 and the problem and thread definitions before Example 2.11 (pp. 7–8).
