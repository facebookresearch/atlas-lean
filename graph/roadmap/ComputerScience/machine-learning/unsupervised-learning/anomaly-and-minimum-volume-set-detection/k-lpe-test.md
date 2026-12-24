# K-LPE anomaly test

Given a nominal sample of size $n\ge 2$ in $[0,1]^d$ with $d\ge 1$, a metric on the
cube and an integer $1\le K<n$, use the K-LPE score $\widehat p_K$ for uniform mixing.
At a chosen significance level $0<\alpha<1$, the **K-LPE test** classifies a test
point $\eta$ in the cube as anomalous if $\widehat p_K(\eta)\le\alpha$ and as nominal
if $\widehat p_K(\eta)>\alpha$.

## Depends on

- [K-LPE anomaly score](k-lpe-score.md)

## Proof depends on

None.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §2, equation (1) and the decision step of the algorithm, pp. 3–4.
