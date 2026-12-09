# Birth-death sojourn time between first passages

This page concerns a birth–death chain on $\{0, \dots, N\}$ absorbed at $0$ and started at or above a level $\ell$. It asks how long the chain is expected to stay in a state $j$ during the stretch that begins when it first reaches $\ell$ and ends when it first reaches $\ell - 1$.

**Setting.** Let $(Z(t))_{t \ge 0}$ be a continuous-time birth–death chain on $\{0, \dots, N\}$, absorbed at $0$. Its birth rates are $\lambda_j$, the rates of the transitions $j \to j+1$, and its death rates are $\mu_j$, the rates of the transitions $j \to j-1$. These rates satisfy $\lambda_0 = \lambda_N = 0$, $\lambda_j \ge 0$ for $1 \le j \le N-1$, $\mu_0 = 0$ and $\mu_j > 0$ for $1 \le j \le N$; so the chain is absorbed at $0$ almost surely in finite time. Indices satisfy $1 \le \ell \le j \le N$, and an empty product equals $1$. For $1 \le k \le N$, the first hitting of $k$ is the first time $t \ge 0$ with $Z(t) = k$; for a chain started at $Z(0) = i \ge \ell$, the first hittings of $\ell$ and of $\ell - 1$ both occur, the first one before the second.

**Lemma.** Let $1 \le \ell \le i \le N$ and $\ell \le j \le N$, and start the chain at $Z(0) = i$. For a birth–death chain absorbed at $0$ with rates $\lambda_j, \mu_j$, the expected total time spent in state $j \ge \ell$ between the first hitting of $\ell$ and of $\ell - 1$ is $\eta_{\ell j} = \frac{\lambda_\ell\cdots\lambda_{j-1}}{\mu_\ell\cdots\mu_j}$; this value is independent of the starting state $i \ge \ell$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Y. Wakano, H. Ohtsuki, Y. Kobayashi and E. Baake, "Evolving genealogies in cultural evolution, the descendant process, and the number of cultural traits", Theoretical Population Biology 168 (2026), 1–18, <https://doi.org/10.1016/j.tpb.2025.12.003>. Numbering as in the preprint arXiv:2505.08677v2, <https://arxiv.org/abs/2505.08677v2>: Section 3.1 (sojourn-time formula) and Appendix A (its proof).
