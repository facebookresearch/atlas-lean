# E-step weights sum to one over the observed set

Let $S_1, \dots, S_N$ be finite sets of
categories and $\pi$ real weights, and let $i$ be an observation with
$\sum_{j \in S_i} \pi_j > 0$. Then $\sum_{j \in S_i} r_{ij} = 1$ for the E-step weights
$r_{ij} = \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", E-step display.
