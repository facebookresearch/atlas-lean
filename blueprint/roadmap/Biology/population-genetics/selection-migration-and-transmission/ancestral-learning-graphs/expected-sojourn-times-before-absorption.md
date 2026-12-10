# Expected sojourn times before absorption

This page concerns a birth–death chain on $\{0, \dots, N\}$ absorbed at $0$. It asks for the expected total time the chain spends in a state $j$ before absorption when it starts from a state $i$, and expresses that time through the chain's sojourn times between first passages.

**Setting.** Let $(Z(t))_{t \ge 0}$ be a continuous-time birth–death chain on $\{0, \dots, N\}$, absorbed at $0$. Its birth rates are $\lambda_j$, the rates of the transitions $j \to j+1$, and its death rates are $\mu_j$, the rates of the transitions $j \to j-1$. These rates satisfy $\lambda_0 = \lambda_N = 0$, $\lambda_j \ge 0$ for $1 \le j \le N-1$, $\mu_0 = 0$ and $\mu_j > 0$ for $1 \le j \le N$. For $1 \le \ell \le j \le N$, the quantity $\eta_{\ell j} = \frac{\lambda_\ell\cdots\lambda_{j-1}}{\mu_\ell\cdots\mu_j}$ (an empty product equals $1$) is the expected total time spent in state $j$ between the first hitting of $\ell$ and of $\ell - 1$. The expected sojourn time in $j$ from $i$ is the expected total time $Z$ spends in state $j$ before absorption at $0$ when $Z(0) = i$.

**Proposition.** For $i, j \in \{1, \dots, N\}$, the expected sojourn time in $j$ from $i$ is $\zeta_{ij} = \sum_{\ell=1}^{\min\{i,j\}}\eta_{\ell j}$.

## Depends on

None.

## Proof depends on

- [Birth-death sojourn time between first passages](birth-death-sojourn-time-between-first-passages.md)

## Sources

- J. Y. Wakano, H. Ohtsuki, Y. Kobayashi and E. Baake, "Evolving genealogies in cultural evolution, the descendant process, and the number of cultural traits", Theoretical Population Biology 168 (2026), 1–18, <https://doi.org/10.1016/j.tpb.2025.12.003>. Numbering as in the preprint arXiv:2505.08677v2, <https://arxiv.org/abs/2505.08677v2>: Section 3.1 (expected sojourn time before absorption).
