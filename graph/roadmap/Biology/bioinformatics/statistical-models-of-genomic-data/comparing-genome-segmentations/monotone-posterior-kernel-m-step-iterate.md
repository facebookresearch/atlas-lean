# EM iterates do not decrease the Hi-C posterior

Let $S_1, \dots, S_N$ be alignable sets of
bin pairs with $N \ge 1$, $\pi^{(0)}$ a probability vector of contact probabilities with
$\sum_{(j,k) \in S_i} \pi^{(0)}_{(j,k)} > 0$ for every read $i$, and spline estimates with
$\mathrm{Spline}(j, k) \ge 0$. Let $\pi^{(t)}$ be the $t$-th iterate of the M-step. Then
$t \mapsto K(\pi^{(t)})$ is nondecreasing, where

$$K(\pi) = \Bigl(\prod_{i=1}^N \sum_{(j,k) \in S_i} \pi_{(j,k)}\Bigr)
\prod_{j\lt k} \pi_{(j,k)}^{N \cdot \mathrm{Spline}(j, k)}$$

is the observed-data likelihood times the kernel of the prior
$\mathrm{Dir}(N \cdot \mathrm{Spline} + 1)$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", E-step and M-step displays.
