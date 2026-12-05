# Cyclomatic complexity of a control-flow graph

McCabe's cyclomatic complexity measures a program by the size of a basis of its control-flow paths rather than by its length: it is the cyclomatic number of the control-flow graph once the exit is joined back to the entry.

**Definition (cyclomatic number).** For a finite graph $G$ with $n$ vertices, $e$ edges and $p$ connected components, the cyclomatic number is $e - n + p$.

**Definition (control graph).** A *program control graph* is a finite directed multigraph with a distinguished entry node $s$ and exit node $t$, in which every node is reachable from $s$ and reaches $t$; nodes are blocks of sequential code and edges are branches.

**Definition (cyclomatic complexity).** The cyclomatic complexity of a control graph $G$ with $n$ nodes and $e$ edges is

$$
v(G) = e - n + 2 ,
$$

where $e$ counts edges with multiplicity, not just distinct ordered pairs of vertices. For natural-number arithmetic use $(e+2)-n$, or compute $e-n+2$ in the integers. Truncating $e-n$ before adding $2$ gives the wrong answer on a straight-line graph: two vertices and one edge have complexity $1$, not $2$.

For a program made of $k$ such graphs (a main program and $k - 1$ subroutines, taken as a graph with $k$ connected components and $n$, $e$ counted over all of them), $v = e - n + 2k$.

**Relation to independent circuits.** A control graph is connected, so adding one edge from $t$ back to $s$ gives a strongly connected graph $G^{+}$ whose cyclomatic number is $(e + 1) - n + 1 = v(G)$. McCabe interprets this number using independent circuits in the augmented directed graph (Section II, Theorem 1).

**Examples.** A straight-line sequence of $n$ blocks has $e = n - 1$, so $v = 1$. An if-then-else (decision node, two branch blocks, join node) has $n = 4$, $e = 4$, so $v = 2$. McCabe's first example graph has $e = 9$, $n = 6$, so $v = 5$, matching the five independent circuits he lists.

## Depends on

- [Cyclomatic number $|E| + 1 - |V|$ of a finite graph](../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-and-cycle-rank/cyclomatic-number.md)

## Proof depends on

None.

## Sources

- Thomas J. McCabe, "A Complexity Measure", *IEEE Transactions on Software Engineering* SE-2(4):308–320, December 1976, [source text](https://doi.org/10.1109/TSE.1976.233837): Section II, "A Complexity Measure": Definition 1 (cyclomatic number $e - n + p$), Theorem 1 (taken from Berge: in a strongly connected graph the cyclomatic number equals the maximum number of linearly independent circuits), the program control graph and its unique entry and exit, and the example with 9 edges and 6 nodes, pp. 308–309; the formula $v = e - n + 2p$ and properties (1)–(6), p. 309; Section IV, "Decomposition" (several components), pp. 309–314.
- Arthur H. Watson and Thomas J. McCabe, *Structured Testing: A Testing Methodology Using the Cyclomatic Complexity Metric*, NIST Special Publication 500-235, Dolores R. Wallace (ed.), National Institute of Standards and Technology, September 1996, [source text](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication500-235.pdf): Section 2.2, "Definition of cyclomatic complexity, v(G)" ($v(G) = e - n + 2$ for a module's control-flow graph), p. 10.
