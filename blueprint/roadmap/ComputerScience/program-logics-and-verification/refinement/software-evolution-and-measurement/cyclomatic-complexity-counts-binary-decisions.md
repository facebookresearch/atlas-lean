# Cyclomatic complexity equals the number of binary decisions plus one

The practical way to compute cyclomatic complexity is to count decisions: each two-way branch adds one to the complexity of a straight-line program. This is a direct consequence of the edge count of a control graph.

**Theorem.** Let $G$ be a program control graph in which the exit node has out-degree $0$ and every other node has out-degree $1$ or $2$, and let $\pi$ be the number of nodes of out-degree $2$ (binary decision predicates). Then $v(G) = \pi + 1$.

More generally, if the exit has out-degree $0$ and every other node $u$ has out-degree $\deg^{+}(u) \ge 1$, then

$$
v(G) = 1 + \sum_{u \neq t} \bigl(\deg^{+}(u) - 1\bigr).
$$

**Proof.** Every edge leaves exactly one node, so $e = \sum_u \deg^{+}(u) = \sum_{u \neq t} (\deg^{+}(u) - 1) + (n - 1)$. Hence $v(G) = e - n + 2 = 1 + \sum_{u \neq t} (\deg^{+}(u) - 1)$. In the binary case each summand is $0$ or $1$, and it is $1$ exactly at the $\pi$ decision nodes. $\square$

**Examples.** A module with three binary decision nodes, $12$ edges and $10$ nodes has $v = 12 - 10 + 2 = 4 = 3 + 1$. A four-way decision together with three binary decisions gives $v = 1 + 3 + 3 = 7$.

**Conventions in counting.** A compound condition such as `if c1 and c2` is usually counted as two decisions, because it is equivalent to two nested binary tests; a case statement with $N$ alternatives contributes $N - 1$.

## Depends on

- [Cyclomatic complexity of a control-flow graph](cyclomatic-complexity.md)

## Proof depends on

- [Cyclomatic complexity of a control-flow graph](cyclomatic-complexity.md)

## Sources

- Thomas J. McCabe, "A Complexity Measure", *IEEE Transactions on Software Engineering* SE-2(4):308–320, December 1976, [source text](https://doi.org/10.1109/TSE.1976.233837): Section V, "Simplification", pp. 314–315: for a structured program, with Mills' count $e = 1 + \delta + 3\pi$ and $n = \delta + 2\pi + 2$, the derivation $v = \pi + 1$, the statement that the complexity of any (unstructured) program is $\pi + 1$, and the conventions for compound predicates and case statements (footnote 3).
- Arthur H. Watson and Thomas J. McCabe, *Structured Testing: A Testing Methodology Using the Cyclomatic Complexity Metric*, NIST Special Publication 500-235, Dolores R. Wallace (ed.), National Institute of Standards and Technology, September 1996, [source text](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication500-235.pdf): Section 4.1, "Counting predicates", pp. 23–24: if all decisions are binary and there are $p$ binary decision predicates then $v(G) = p + 1$, with the argument that each node with two out-edges raises $e$ by one; the multiway rule adding out-degree minus one per decision node, and the examples of complexity 4 (12 edges, 10 nodes) and 7 (Figures 4-1 and 4-3).
