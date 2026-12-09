# Three-way Sørensen index three-quarters bound

This page asks how large the three-way Sørensen similarity of three objects can be when no feature is shared by all three of them. The answer gives a justifiable threshold for pruning 3-way Sørensen networks.

A 3-way network is a hypergraph $G = (V, E)$ whose edges are 3-element subsets $\{v_x, v_y, v_z\}$ of the node set. To weight an edge, represent each object (for instance a genome) by a vector of nonnegative feature counts (gene-family copy numbers). For objects $A, B, C$ viewed as feature sets, with $a, b, c$ their numbers of features, $ab, ac, bc$ the numbers shared by each pair and $abc$ the number shared by all three, the three-way Sørensen index is

$$S_3(ABC) = \frac{3}{2}\cdot\frac{ab + ac + bc - abc}{a + b + c}.$$

**Theorem.** If no feature is present in all three objects ($abc = 0$), then $S_3(ABC) \le \tfrac34$, with equality when every feature lies in exactly two of the objects.

## Expansion

With $abc = 0$, each feature of $A \cup B \cup C$ lies in one or two of the sets, so $a + b + c = 2(ab + ac + bc) + \bar a + \bar b + \bar c$, where $\bar a, \bar b, \bar c$ count features unique to one object. Hence $S_3 = \tfrac32 (ab+ac+bc)/(2(ab+ac+bc) + \bar a + \bar b + \bar c) \le \tfrac34$.

## Sources

- D. A. Weighill and D. A. Jacobson, "3-way networks: application of hypergraphs for modelling increased complexity in comparative genomics", *PLOS Computational Biology* 11 (2015), e1004079, Theorem 1. <https://doi.org/10.1371/journal.pcbi.1004079> (PMC4376783)
