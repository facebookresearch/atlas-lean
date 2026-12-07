# Alignment likelihood given the true origin

For alignable sets $S_1, \dots, S_N$ of bin
pairs, a read $i$ and a vector $y$ of natural numbers indexed by bin pairs,

$$P(y) = \prod_{q} \bigl[\mathbf 1(y_q = 1,\ q \in S_i) +
\mathbf 1(y_q \ne 1,\ q \notin S_i)\bigr],$$

the product running over all bin pairs $q$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", proof of Lemma 1.
