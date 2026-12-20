# Lai-Robbins asymptotic lower bound

Let $\mathcal{E} = \mathcal{M}_1 \times \dots \times \mathcal{M}_k$ be a class of $k$-armed stochastic bandits
whose arm distributions have finite means. A policy is consistent over $\mathcal{E}$ if
$R_n(\nu) = o(n^p)$ for every $\nu \in \mathcal{E}$ and every $p > 0$. For $P \in \mathcal{M}_i$ and $\mu^*$
define $d_{\inf}(P, \mu^*, \mathcal{M}_i) = \inf\{\mathrm{KL}(P, P') : P' \in \mathcal{M}_i,\ \mu(P') > \mu^*\}$,
with $\inf \emptyset = \infty$. For every consistent policy, every $\nu \in \mathcal{E}$ and every
suboptimal arm $i$ (gap $\Delta_i > 0$),
$\liminf_{n \to \infty} \mathbb{E}[T_i(n)] / \log n \ge 1 / d_{\inf}(P_i, \mu^*, \mathcal{M}_i)$ (with $1/\infty = 0$
and $1/0 = \infty$), and hence
$\liminf_{n \to \infty} R_n / \log n \ge \sum_{i : \Delta_i > 0} \Delta_i / d_{\inf}(P_i, \mu^*, \mathcal{M}_i)$.
For the class of Gaussian arms with unit variance, $d_{\inf} = \Delta_i^2/2$ and the bound becomes
$\sum_{i : \Delta_i > 0} 2/\Delta_i$.

## Remarks

*The source.* In Lattimore and Szepesvári's Definition 16.1 (p. 207), a policy $\pi$ is consistent over a class of
bandits $\mathcal E$ when $\lim_{n \to \infty} R_n(\pi, \nu)/n^p = 0$ for every $\nu \in \mathcal E$ and every
$p > 0$. On the same page they take a family $\mathcal M$ of distributions with finite means, write $\mu(P)$ for the
mean of $P$, and, given $\mu^* \in \mathbb R$ and $P \in \mathcal M$ with $\mu(P) < \mu^*$, set
$d_{\inf}(P, \mu^*, \mathcal M) = \inf_{P' \in \mathcal M} \{\mathrm D(P, P') : \mu(P') > \mu^*\}$ (p. 207). Their
Theorem 16.2 (Eq. (16.2), p. 207) concerns $\mathcal E = \mathcal M_1 \times \dots \times \mathcal M_k$ and a policy
$\pi \in \Pi_{\mathrm{cons}}(\mathcal E)$ consistent over it: every $\nu = (P_i)_{i=1}^k \in \mathcal E$ satisfies
$\liminf_{n \to \infty} R_n/\log(n) \ge c^*(\nu, \mathcal E) = \sum_{i : \Delta_i > 0} \Delta_i / d_{\inf}(P_i, \mu^*,
\mathcal M_i)$, with $\Delta_i$ the suboptimality gap of arm $i$ in $\nu$ and $\mu^*$ the optimal arm's mean. The proof
establishes, for each suboptimal arm $i$, the bound $\liminf_{n \to \infty} \mathbb E_{\nu\pi}[T_i(n)]/\log(n) \ge
1/d_i$ with $d_i = d_{\inf}(P_i, \mu^*, \mathcal M_i)$ (pp. 207–208). For the Gaussian family
$\mathcal M = \{\mathcal N(\mu, \sigma^2) : \mu \in \mathbb R\}$ and $P = \mathcal N(\mu, \sigma^2)$ with mean below
$\mu^*$, their Table 16.1 lists $d_{\inf}(P, \mu^*, \mathcal M) = (\mu - \mu^*)^2/(2\sigma^2)$ (p. 209).

*The statement and the source.* The statement defines $d_{\inf}(P, \mu^*, \mathcal M_i)$ for every
$P \in \mathcal M_i$ and every $\mu^*$ (the source takes $\mu(P) < \mu^*$), with $\inf \emptyset = \infty$, and
reads $1/\infty = 0$ and $1/0 = \infty$. It states the bound on the pull counts, which the source proves within its
proof of Theorem 16.2, and the Gaussian case with unit variance, the case $\sigma^2 = 1$ of Table 16.1.

*In the declaration.* As its docstring states, the lower limits are taken in $[0, \infty]$: $R_n/\log n$ is the
quotient of the values of $R_n$ and $\log n$ in $[0, \infty]$, where $R_n \ge 0$, and the rounds $n \le 1$, where
$\log n = 0$, do not change the lower limits. $d_{\inf}$ is the infimum in $[0, \infty]$ of the relative entropy, with
$\mu(P') = \int x \, dP'(x)$, and $\mathbb E[T_i(n)]$ is the expected pull count under the canonical bandit model.
Arms are counted from $0$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Definition 16.1
  (consistency), the definition of $d_{\inf}$ and Theorem 16.2 (p. 207), whose proof establishes the bound on
  $\mathbb{E}[T_i(n)]$ (p. 208), and Table 16.1, the unit-variance Gaussian class among others (p. 209).
  <https://tor-lattimore.com/downloads/book/book.pdf>
