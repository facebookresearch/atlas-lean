# Joint likelihood as a product of powers

For contact probabilities $\pi$ and true origins
$z_1, \dots, z_N$, with $Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)]$,

$$\prod_{i=1}^N \prod_{j\lt k} \pi_{(j,k)}^{Z_{i,(j,k)}} =
\prod_{j\lt k} \pi_{(j,k)}^{\sum_{i=1}^N Z_{i,(j,k)}}.$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", posterior display before the E-step.
