# Degree-preserving randomization of signed directed graphs

**Setting.** A signed causal graph is a simple directed graph $G = (V, E)$ with a sign $\pm$ on every edge, used as a model of up- and downregulation in a cell. Let $\mathcal F(G)$ be the family of signed simple digraphs on $V$ that are connected (as $G$ is) and have, at every vertex, the same positive in-degree, negative in-degree, positive out-degree and negative out-degree as $G$. A null distribution for causal-graph hypothesis scores is the uniform distribution on $\mathcal F(G)$.

**Moves.** A *same-sign edge switch* takes two edges $(a, b)$, $(c, d)$ of equal sign with no common endpoint and replaces them by $(a, d)$, $(c, b)$ with that sign. A *same-sign triangle flip* replaces a directed 3-cycle $(a, b), (b, c), (c, a)$ of equal sign by the reversed cycle $(a, c), (c, b), (b, a)$. A move is legal if the result is simple and connected; both moves preserve all four signed degree sequences.

**Statement** (Chindelevitch et al. 2012, Results, "Causal Graph Randomization"). For undirected graphs, edge switches give an ergodic chain whose stationary law is uniform on the degree-preserving family, and for directed unsigned graphs adding triangle flips restores ergodicity when connectedness is not imposed. For signed digraphs the same-sign moves do not in general reach all of $\mathcal F(G)$. Two obstructions are:

- a *strong quadrilateral*: edges $(a, b)$, $(c, d)$ of one sign together with edges $(a, d)$, $(c, b)$ of the opposite sign; swapping all four signs stays in $\mathcal F(G)$ but neither single switch is legal, since each would create a parallel edge;
- a *strong triangle*: a 3-cycle $(a, b), (b, c), (c, a)$ of one sign together with the reversed 3-cycle of the opposite sign; flipping both stays in $\mathcal F(G)$ but neither single flip is legal.

## Proof sketch

Each switch on a strong quadrilateral is blocked because its two replacement arcs already have edges of the opposite sign. The source uses the prospect of getting around obstructions like this to motivate a sampler: draw two edges uniformly, then try a switch if they are disjoint or a triangle flip if they are on a directed triangle, requiring matching signs. The sampler checks connectivity in batches, rolls back after a failed check and adjusts the batch size multiplicatively (Results, “Causal Graph Randomization”, Algorithm). The sampler's uniformity rests on the assumption that these moves connect $\mathcal F(G)$ in the sparse regime; the obstructions show that this is not automatic.

## Remarks

The source's claims beyond the statement above. Chindelevitch et al. suggest that auxiliary edges can often help bypass local obstructions in large sparse graphs. For a strong triangle they illustrate a sequence that uses three disjoint auxiliary edges, away from the triangle and of the same sign as one of its cycles. Three switches remove that cycle, a triangle flip reverses the other, and five more switches install the first cycle with its orientation reversed and restore the auxiliary edges (Results, “Causal Graph Randomization”, challenges and Figure 6).

## Sources

- L. Chindelevitch, P.-R. Loh, A. Enayetallah, B. Berger and D. Ziemek, "Assessing statistical significance in causal graphs", BMC Bioinformatics 13 (2012), 35, Results ("Causal Graph Randomization": problem definition, challenges, Figures 5–6, algorithm), <https://doi.org/10.1186/1471-2105-13-35>, PMCID PMC3307026.
