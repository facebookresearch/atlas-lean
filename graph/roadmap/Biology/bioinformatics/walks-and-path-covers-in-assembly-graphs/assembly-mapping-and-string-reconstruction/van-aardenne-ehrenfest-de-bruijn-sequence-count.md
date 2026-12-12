# Van Aardenne-Ehrenfest-de Bruijn count of de Bruijn sequences

The number of de Bruijn sequences of order n over a k-letter alphabet, counted as cyclic sequences, is (k!)^(k^(n-1)) / k^n; it follows from the BEST count of Eulerian circuits and the spectrum of the de Bruijn graph.

Let $k\ge2$ and $n\ge1$. The de Bruijn graph $B(k,n-1)$ is the directed multigraph with vertex set $\Sigma^{n-1}$ for a $k$-letter alphabet $\Sigma$ and an edge $a_1\cdots a_n$ from $a_1\cdots a_{n-1}$ to $a_2\cdots a_n$ for every word of length $n$ (for $n=1$, one vertex with $k$ loops). Every vertex has in- and out-degree $k$, and de Bruijn sequences of order $n$, counted as cyclic sequences, correspond bijectively to Eulerian circuits of $B(k,n-1)$ counted up to cyclic rotation. By the BEST theorem, the number of Eulerian circuits of a connected Eulerian digraph $G$ up to rotation is $t_w(G)\prod_v(\deg^+(v)-1)!$, where $t_w(G)$ counts spanning arborescences oriented toward a fixed vertex $w$; to choose one representative per rotation class, fix a first outgoing edge at $w$.

**Theorem (van Aardenne-Ehrenfest–de Bruijn, 1951).** Under the hypotheses above, $t_w(B(k,n-1))=k^{\,k^{n-1}-n}$ for every vertex $w$, and

$$
\#\{\text{de Bruijn sequences of order }n\text{ over }k\text{ letters}\}=k^{\,k^{n-1}-n}\,\big((k-1)!\big)^{k^{n-1}}=\frac{(k!)^{k^{n-1}}}{k^{n}} .
$$

The adjacency matrix $A$ of $B(k,n-1)$ satisfies $A^{n-1}=J$, the all-ones matrix of size $N=k^{n-1}$, so its eigenvalues are $k$ once and $0$ otherwise, and the Laplacian $kI-A$ has eigenvalues $0$ once and $k$ with multiplicity $N-1$. For an Eulerian digraph all $t_w$ are equal and their sum is the product of the nonzero Laplacian eigenvalues, so $t_w=k^{N-1}/N=k^{k^{n-1}-n}$. The BEST theorem and this enumeration are presented with proofs in the cited volume of Stanley.

## Depends on

- [De Bruijn sequence of order `n`](../../../../Combinatorics/combinatorics-on-words/finite-words/de-bruijn-sequences/is-de-bruijn.md)

## Proof depends on

- [De Bruijn multigraph of a string](../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/de-bruijn-edges.md)
- [De Bruijn sequence of order `n`](../../../../Combinatorics/combinatorics-on-words/finite-words/de-bruijn-sequences/is-de-bruijn.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. De Bruijn graphs, their Eulerian circuits up to rotation and the correspondence with de Bruijn sequences.
2. Spectrum of the de Bruijn graph from A^{n-1}=J and the arborescence count k^{k^{n-1}-n}.
3. Combination with the BEST count of Eulerian circuits.

## Sources

- [R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press (1999)](https://doi.org/10.1017/CBO9780511609589)
- T. van Aardenne-Ehrenfest and N. G. de Bruijn, *Circuits and trees in oriented linear graphs*, Simon Stevin 28 (1951), 203-217.
