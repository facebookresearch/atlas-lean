# Clusters and c-clusters of a species matrix

Let $S$ be the row set of a species matrix. For a nonempty proper subset $G$ of $S$, put $G'=S\setminus G$. For each character $c$, write

$$
B_c(G)=\{s_c:s\in G\}\cap\{s_c:s\in G'\}
$$

for the states seen on both sides. A character is **distinguishing** if $B_c(G)$ is empty and **common** otherwise.

The unordered partition $\{G,G'\}$ is a **split** of the matrix if $|B_c(G)|\le 1$ for every character. It is a **c-split** if it is a split and at least one character is distinguishing. Either side of a split is called a **cluster**; either side of a c-split is called a **c-cluster**.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)

## Proof depends on

None.

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.3, p. 64, Definitions 2–3 and the partition count immediately following them.
