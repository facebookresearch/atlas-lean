# Joint likelihood of alignments and true origins

For contact probabilities $\pi$ and true
origins $z_1, \dots, z_N$,

$$P(\mathbf Y, \mathbf Z \mid \pi) = \prod_{i=1}^N \prod_{j\lt k} \pi_{(j,k)}^{Z_{i,(j,k)}},
\qquad Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)].$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1.
