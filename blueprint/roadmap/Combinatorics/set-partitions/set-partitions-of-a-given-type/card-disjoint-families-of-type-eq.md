# The number of families of disjoint blocks of a given type

Let $X$ be a finite set, $I$ a
finite set of positive integers and $x : I \to \mathbb{N}$ with $\sum_{j \in I} j x_j \le |X|$.
The number of families of pairwise disjoint subsets of $X$ with exactly $x_j$ blocks of size $j$
for each $j \in I$, and no other blocks, is

$$\frac{|X|!}{\prod_{j \in I} (j!)^{x_j} x_j! \cdot \bigl(|X| - \sum_{j \in I} j x_j\bigr)!},$$

with the division of natural numbers (it is exact by `card_disjointFamiliesOfType_mul`).
