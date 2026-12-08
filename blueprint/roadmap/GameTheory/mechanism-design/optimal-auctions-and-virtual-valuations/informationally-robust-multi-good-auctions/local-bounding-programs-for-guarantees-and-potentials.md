# Local bounding programs for guarantees and potentials

In the setting of [maximum guarantee and minimum potential](maximum-guarantee-and-minimum-potential.md), fix $k \in \mathbb N$ and let

$$
X_i(k) = \{l/k : l \in \mathbb N,\ 0 \le l \le k^2\}, \qquad X(k) = \prod_i X_i(k).
$$

For $f : X(k) \to \mathbb R$, define the discrete derivatives in coordinate $i$, writing $f(x_i, x_{-i})$ for $f(x)$:

- $\nabla_i^+ f(x) = (k - 1)\big(f(x_i + 1/k, x_{-i}) - f(x)\big)$ if $x_i < k$, and $0$ if $x_i = k$;
- $\nabla_i^- f(x) = k f(0, x_{-i})$ if $x_i = 0$, $k\big(f(x) - f(x_i - 1/k, x_{-i})\big)$ if $0 < x_i < k$, and $f(k, x_{-i}) - f(k - 1/k, x_{-i})$ if $x_i = k$;
- $\tilde\nabla_i^+ f(x) = k\big(f(x_i + 1/k, x_{-i}) - f(x)\big)$ if $x_i < k - 1/k$, $f(k, x_{-i}) - k f(k - 1/k, x_{-i})$ if $x_i = k - 1/k$, and $-f(k, x_{-i})$ if $x_i = k$.

Let $\mathcal M_k^0$ be the outcome functions $m : X(k) \to \Delta(\Omega)$ for which the action $0$ is participation secure for every agent, and $\mathcal I_k$ the distributions on $X(k) \times \Theta$ with marginal $\mu$ on $\Theta$. The *lower bounding program* (LB-G-k) is

$$
\max_{m \in \mathcal M_k^0} \sum_\theta \mu(\theta) \min_{x} \sum_\omega \Big( w(\omega, \theta)\, m(\omega \mid x) + \sum_i u_i(\omega, \theta)\, \nabla_i^+ m(\omega \mid x) \Big),
$$

and the *upper bounding program* (UB-P-k) is

$$
\min_{\sigma \in \mathcal I_k} \sum_x \max_\omega \sum_\theta \Big( w(\omega, \theta)\, \sigma(x, \theta) - \sum_i u_i(\omega, \theta)\, \tilde\nabla_i^+ \sigma(x, \theta) \Big).
$$

## Depends on

- [Maximum guarantee and minimum potential](maximum-guarantee-and-minimum-potential.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 3.1, equations (1)–(8) and the programs (LB-G-k) and (UB-P-k) (pp. 1398–1401).
