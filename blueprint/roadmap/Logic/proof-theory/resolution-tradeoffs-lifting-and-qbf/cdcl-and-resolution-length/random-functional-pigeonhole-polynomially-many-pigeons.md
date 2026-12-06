# Resolution length for random functional pigeonhole formulas with polynomially many pigeons

Fix an integer $k\ge 2$ and a constant $\varepsilon>0$. Let $n$ tend to infinity, put $m=n^k$, and take left degree

$$
\Delta=\left\lceil\left(\frac{16k}{\varepsilon}\right)^2\right\rceil.
$$

On a bipartite graph with $m$ pigeons on the left and $n$ holes on the right, choose each pigeon's neighbourhood independently and uniformly among the $\Delta$-element subsets of the holes. There is one Boolean variable for each edge. The CNF $\mathrm{FPHP}(G)$ says that every pigeon selects at least one neighbour, no pigeon selects two neighbours, and no hole is selected by two pigeons; it does **not** require that every hole be selected.

With probability tending to one, every resolution refutation of $\mathrm{FPHP}(G)$ has length at least $\exp(c n^{1-\varepsilon})$ for a constant $c>0$ independent of $n$. Length counts the clause lines of the refutation. The square in the degree applies to the entire ratio. Rounding up satisfies the degree lower bound of Corollary 15; the restriction $m>n$ is the pigeonhole regime of the paper.

## Depends on

- [Resolution refutation](../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)

## Proof depends on

None.

## Sources

- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020, [doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 17 and its degree condition in Corollary 15, §4.1, p. 28:14; clauses (1a)–(1c), p. 28:2; the graph distribution and refutation length in §2.
