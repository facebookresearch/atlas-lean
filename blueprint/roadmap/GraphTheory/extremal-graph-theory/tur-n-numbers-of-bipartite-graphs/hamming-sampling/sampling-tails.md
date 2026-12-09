# Vertex and edge tails under two-sided sampling

For $j,r\ge0$, sample $S$ in the bipartite Hamming host with retention probability $p=2^{-\beta j}$. Let $V=|S|$ and let $E$ count the edges of $G_{j,r}(S)$. Put $M=2^j$ and $B=\sum_{t=0}^{r}\binom jt$, the number of words in a radius-$r$ ball. The means are $\nu=\mathbb E[V]=2pM$ and $\mu=\mathbb E[E]=p^2MB$. The upper tail for vertices and the lower tail for edges satisfy

$$
\Pr(V\ge 3pM)\le\frac4\nu,\qquad
\Pr(E<\mu/2)\le\frac4\mu+\frac8{pM}.
$$

## Depends on

- [The retained bipartite Hamming host](retained-host.md)

## Proof depends on

- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Proof sketch

For vertices the variance is at most $\nu$. For edges one must also count pairs sharing a left or a right endpoint: the variance is at most $\mu+2p^3MB^2$. Applying Chebyshev's inequality at half of each mean gives the two bounds.

## Sources

- [Vertex mean and its integral](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15043-L15059)
- [Vertex count and expectation](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15180-L15212)
- [Vertex variance and upper tail](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15286-L15381)
- [Hamming ball size](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15937-L15952)
- [Edge mean](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16202-L16231)
- [Edge count as an expectation](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16435-L16470)
- [Edge count in the induced graph](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16829-L16835)
- [Endpoint decomposition](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16270-L16313)
- [Edge variance](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16618-L16629)
- [Edge lower tail](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16669-L16750)
