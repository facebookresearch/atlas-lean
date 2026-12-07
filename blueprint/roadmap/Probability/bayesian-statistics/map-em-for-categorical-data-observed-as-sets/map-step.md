# Posterior-mode M-step

For finite sets $S_1, \dots, S_N$ of categories, real pseudo-counts
$c$ and real weights $\pi$, the M-step is

$$\pi'_j = \frac{E_j + c_j}{N + \sum_{j'} c_{j'}},$$

where $E_j = \sum_{i=1}^N \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ is the expected
count of category $j$. In Lean the quotient is $0$ when its denominator is $0$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", M-step display.
