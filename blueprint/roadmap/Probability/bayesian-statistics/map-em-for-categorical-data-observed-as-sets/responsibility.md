# E-step weights of set-valued observations

For finite sets $S_1, \dots, S_N$ of
categories and real weights $\pi$ on the categories, the E-step weight of category $j$ for
observation $i$ is

$$r_{ij} = \frac{\pi_j}{\sum_{j' \in S_i} \pi_{j'}} \, \mathbf 1[j \in S_i].$$

In Lean the quotient is $0$ when its denominator is $0$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", E-step display.
