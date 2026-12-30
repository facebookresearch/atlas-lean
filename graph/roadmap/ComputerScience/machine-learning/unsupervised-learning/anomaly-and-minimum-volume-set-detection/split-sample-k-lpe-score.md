# Split-sample K-LPE score

Let $n=2m+1$ with $m\ge 1$ an integer. Divide the nominal observations in
$[0,1]^d$, $d\ge 1$, into $S_1=(x_0,\ldots,x_m)$ and $S_2=(x_{m+1},\ldots,x_{2m})$.
For an integer $1\le K\le m$, take the Euclidean distance to the $K$-th neighbor:
$R_{S_1}(x_i)$ excludes index $i$ from the first block and $R_{S_2}(\eta)$ uses the
entire second block for the test point $\eta$ in the cube. Count distances with
multiplicity. In terms of the
[$K$-th nearest-neighbour distance](../../../../Biology/cancer-genomics/tumour-phylogenies-and-copy-number-evolution/knn-distance.md),
$R_{S_1}(x_i)$ is that distance at index $i$ of the family $S_1$, and
$R_{S_2}(\eta)$ is that distance at the index of $\eta$ in the family $S_2$ with
$\eta$ added.

For a uniform mixing density, the **split-sample score** in the K-LPE analysis
uses the following sum of indicators:

$$
\widehat p_K^{\mathrm{split}}(\eta)=\frac{1}{m}\sum_{i=0}^m
\mathbf{1}\{R_{S_2}(\eta)\le R_{S_1}(x_i)\}.
$$

This uses the printed divisor $m$ for the $m+1$ indices of $S_1$.

The definition takes arbitrary natural numbers $d$, $m$ and $K$. The rank $K=0$ is
read as $1$, every radius is $0$ when $K>m$, and the quotient by $m=0$ is $0$.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §2, pp. 2–3, and §3, split before Theorem 2 and uniform case after it, p. 5, Lemma 5 and metric after its proof, p. 7.
