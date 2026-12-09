# Expected counts sum to the number of observations

Let $S_1, \dots, S_N$ be finite sets
of categories and $\pi$ real weights with $\sum_{j \in S_i} \pi_j > 0$ for every observation $i$.
Then the expected counts $E_j = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$
satisfy $\sum_j E_j = N$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", M-step display.
