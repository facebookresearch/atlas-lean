# Joint likelihood through Lemma 1

For alignable sets $S_1, \dots, S_N$ of bin pairs,
contact probabilities $\pi$ and true origins $z_1, \dots, z_N$, with
$Y_i = (\mathbf 1[q \in S_i])_q$ and $Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)]$,

$$\prod_{i=1}^N \prod_{j\lt k} \bigl[P(Y_i \mid Z_{i,(j,k)} = 1) \, \pi_{(j,k)}\bigr]^{Z_{i,(j,k)}}
= \prod_{i=1}^N \prod_{j\lt k} \pi_{(j,k)}^{Z_{i,(j,k)}},$$

where $P(Y_i \mid Z_{i,(j,k)} = 1)$ is the alignment likelihood of $Y_i$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1.
