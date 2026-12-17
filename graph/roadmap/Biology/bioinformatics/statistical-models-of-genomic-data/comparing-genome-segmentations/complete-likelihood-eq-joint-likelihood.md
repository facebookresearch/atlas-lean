# The joint likelihood is the complete-data likelihood

For alignable sets
$S_1, \dots, S_N$ of bin pairs, contact probabilities $\pi$ and true origins $z_1, \dots, z_N$
with $z_i \in S_i$ for every read $i$,

$$\prod_{i=1}^N \mathbf 1[z_i \in S_i] \, \pi_{z_i} =
\prod_{i=1}^N \prod_{j\lt k} \pi_{(j,k)}^{Z_{i,(j,k)}}.$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", Lemma 1 and the display of $P(\mathbf Y, \mathbf Z \mid \pi)$.
