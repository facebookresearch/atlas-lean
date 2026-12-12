# The uni-read M-step is the Dirichlet posterior mode

Let $S_1, \dots, S_N$ be alignable
sets of bin pairs with $S_i = \{z_i\}$ for every read $i$, $N \ge 1$, $\pi$ contact probabilities
with nonnegative entries and $\pi_{z_i} > 0$ for every $i$, and spline estimates with
$\mathrm{Spline}(j, k) \ge 0$. Write $n_{(j,k)} = \sum_{i=1}^N \mathbf 1[z_i = (j, k)]$ and
$\pi'$ for the M-step. Then for every probability vector $q$ on the bin pairs,

$$\prod_{j\lt k} q_{(j,k)}^{n_{(j,k)} + N \cdot \mathrm{Spline}(j, k)} \le
\prod_{j\lt k} (\pi'_{(j,k)})^{n_{(j,k)} + N \cdot \mathrm{Spline}(j, k)}.$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", posterior display before the E-step and M-step display.
