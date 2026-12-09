# The observed-data posterior is nondecreasing along EM iterates

Let $S_1, \dots, S_N$ be
finite sets of categories, $\pi^{(0)}$ a probability vector with $\sum_{j \in S_i} \pi^{(0)}_j > 0$
for every observation $i$, and $c$ nonnegative pseudo-counts with $N + \sum_j c_j > 0$. Let
$\pi^{(t)}$ be the $t$-th iterate of the M-step
$\pi \mapsto \bigl((E_j(\pi) + c_j) / (N + \sum_{j'} c_{j'})\bigr)_j$, where
$E_j(\pi) = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$. Then
$t \mapsto K(\pi^{(t)})$ is nondecreasing, where
$K(\pi) = (\prod_i \sum_{j \in S_i} \pi_j) \prod_j \pi_j^{c_j}$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", E-step and M-step displays.
