# Upper bound on linear regions of deep ReLU networks

A feedforward ReLU network on $\mathbb{R}^{n_0}$ with $L$ hidden layers of widths $n_1, \dots, n_L$ has at most $\prod_{\ell=1}^L \sum_{j=0}^{d_\ell} \binom{n_\ell}{j}$ maximal linear regions.

Let $n_0 \ge 1$ and $L \ge 1$ be integers, and let $N : \mathbb{R}^{n_0} \to \mathbb{R}^{n_{L+1}}$ be a feedforward neural network with ReLU activation $\sigma(t) = \max(t, 0)$ and $L$ hidden layers of widths $n_1, \dots, n_L \ge 1$. For each layer $\ell \in \{1, \dots, L\}$, define the bottleneck dimension

$$
d_\ell = \min(n_0, n_1, \dots, n_{\ell - 1}).
$$

A **linear region** of $N$ is a maximal connected open subset of $\mathbb{R}^{n_0}$ on which the active/inactive state of every hidden neuron is constant. Using the binomial convention $\binom{n}{j} = 0$ for $j > n$, the total number $R(N)$ of linear regions of $N$ satisfies

$$
R(N) \le \prod_{\ell=1}^{L} \sum_{j=0}^{d_\ell} \binom{n_\ell}{j}.
$$

In particular, for constant width $n_1 = \dots = n_L = n \ge n_0$, the bound simplifies to $R(N) \le \bigl(\sum_{j=0}^{n_0} \binom{n}{j}\bigr)^L = O(n^{L n_0})$.

## Sources

- T. Serra, C. Tjandraatmadja, and S. Ramalingam, *Bounding and counting linear regions of deep neural networks*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 4558–4566, §3 (the product bound, credited there to Montúfar (2017)) and Theorem 1 (the tighter sum bound). <https://proceedings.mlr.press/v80/serra18b.html>
- M. Raghu, B. Poole, J. Kleinberg, S. Ganguli, and J. Sohl-Dickstein, *On the expressive power of deep neural networks*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2847–2854, Theorem 1 (constant-width $O(n^{L n_0})$ bound). <https://proceedings.mlr.press/v70/raghu17a.html>
