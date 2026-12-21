# K-LPE anomaly score

Fix a metric on $[0,1]^d$ with $d\ge 1$. Let $S=(x_1,\ldots,x_n)$ be a nominal
sample in the cube and $\eta$ a test point there. Take integers $n\ge 2$ and
$1\le K\le n-1$. Let $R_i$ be the $K$-th smallest distance from $x_i$ to the
other sample points, omitting index $i$. Let $R_S(\eta)$ be the $K$-th smallest
of all $n$ distances from $\eta$ to the sample. Count distances with multiplicity.
In terms of the linked $K$-th nearest-neighbour distance, $R_i$ is that distance
at index $i$ of the family $S$, and $R_S(\eta)$ is that distance at the index of
$\eta$ in the family $S$ with $\eta$ added.

For a uniform mixing density on the cube, the **K-LPE score** (localized p-value
estimation) is the fraction of sample radii at least as large as the test radius.
With $\mathbf{1}$ denoting an indicator, this is

$$
\widehat p_K(\eta)=\frac{1}{n}\sum_{i=1}^n
\mathbf{1}\{R_S(\eta)\le R_i\}.
$$

## Depends on

- [The `κ`-th nearest-neighbour distance](../../../../Biology/cancer-genomics/tumour-phylogenies-and-copy-number-evolution/knn-distance.md)

## Proof depends on

None.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §2, nearest-neighbor graph and equation (1), pp. 2–3.
