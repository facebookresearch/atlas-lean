# EM ascent for the observed-data posterior

Let $S_1, \dots, S_N$ be finite sets of
categories, $\pi$ a probability vector (nonnegative entries summing to $1$) with
$\sum_{j \in S_i} \pi_j > 0$ for every observation $i$, and $c$ nonnegative pseudo-counts with
$N + \sum_j c_j > 0$. Let $\pi'$ be the M-step
$\pi'_j = (E_j + c_j) / (N + \sum_{j'} c_{j'})$, where
$E_j = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$. Then the observed-data
posterior kernel $K(\pi) = (\prod_i \sum_{j \in S_i} \pi_j) \prod_j \pi_j^{c_j}$ satisfies
$K(\pi) \le K(\pi')$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", E-step and M-step displays.
