# The prior density factor is the joint likelihood

Let $e$ enumerate the bin pairs as
$0, \dots, n$ and let $z_1, \dots, z_N$ be true origins. For every vector $\theta$ with nonnegative
entries,

$$\prod_m \theta_m^{\sum_i Z_{i,e^{-1}(m)}} =
\prod_{i=1}^N \prod_{j\lt k} \theta_{e(j,k)}^{Z_{i,(j,k)}},$$

the product on the left taken in $[0, \infty]$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1.
