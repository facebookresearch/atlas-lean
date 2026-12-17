# Nešetřil–Poljak k-clique detection via fast matrix multiplication

Nešetřil and Poljak reduce finding a $3t$-clique to finding a triangle in the graph whose vertices are the $t$-cliques, and solve that with fast matrix multiplication. A $k$-clique in an $n$-vertex graph is thus found in time $O(n^{\omega t + q})$ for $k = 3t + q$.

**Theorem (Nešetřil and Poljak, 1985).** Let $\alpha \in [2,3]$ be a real number such that the product of two $N \times N$ matrices with integer entries can be computed with $O(N^{\alpha})$ arithmetic operations. Fix an integer $k \ge 3$ and write $k = 3t + q$ with integers $t \ge 1$ and $q \in \{0, 1, 2\}$. There is a deterministic algorithm that, given a finite simple graph $G$ with $n$ vertices by its adjacency matrix, decides whether $G$ contains a clique of $k$ vertices (and finds one if it does) in time

$$
O\big(n^{\alpha t + q}\big),
$$

where the constant depends on $k$ and integers of $O(\log n)$ bits are manipulated at unit cost. Consequently, for every $\varepsilon > 0$ the time is $O(n^{(\omega + \varepsilon)t + q})$, where $\omega$ is the matrix multiplication exponent.

## Expansion

For $q = 0$, build the auxiliary graph $H$ whose vertices are the $t$-cliques of $G$ (at most $\binom{n}{t} = O(n^t)$ of them), two of them adjacent when they are disjoint and their union is a $2t$-clique of $G$. Then $G$ has a $3t$-clique if and only if $H$ has a triangle, because three pairwise compatible $t$-cliques are disjoint with all cross pairs adjacent. Triangle detection in $H$ uses one product of $O(n^t) \times O(n^t)$ $0/1$ matrices, $O(n^{\alpha t})$ operations, after which a witness triangle (hence a $k$-clique) is read off. For $q \in \{1, 2\}$, enumerate the $O(n^q)$ choices of a $q$-clique $Q$ and search for a $3t$-clique in the common neighbourhood of $Q$.

The proof needs the clique–triangle correspondence in $H$ and the matrix-multiplication triangle test; entries of the products are at most $n^t$, so all integers have $O(\log n)$ bits for fixed $k$.

Key unstated prerequisites needed before this node is ready for formalization:

- Correspondence lemma: $G$ has a $3t$-clique if and only if the compatibility graph on $t$-cliques has a triangle, and triangles map back to $3t$-cliques.
- Triangle detection by one matrix product: $A^2$ and $A$ have a common nonzero position iff a triangle exists, and a witness is found from that position in linear extra time.
- Definition of the matrix multiplication exponent $\omega$ as an infimum of achievable exponents.

## Depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Proof depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Sources

- J. Nešetřil and S. Poljak, "On the complexity of the subgraph problem", Commentationes Mathematicae Universitatis Carolinae 26(2) (1985), 415–419, [https://dml.cz/handle/10338.dmlcz/106381](https://dml.cz/handle/10338.dmlcz/106381) (main result: detection of complete subgraphs via fast matrix multiplication).
- F. Eisenbrand and F. Grandoni, "On the complexity of fixed parameter clique and dominating set", Theoretical Computer Science 326(1-3) (2004), 57–67, [https://doi.org/10.1016/j.tcs.2004.05.009](https://doi.org/10.1016/j.tcs.2004.05.009) (introduction: statement of the Nešetřil–Poljak bound $O(n^{\omega t + q})$ for $k = 3t + q$, which this paper refines by rectangular matrix multiplication).
