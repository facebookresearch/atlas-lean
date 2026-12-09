# Moments of path integrals of a birth-death chain

This page concerns the integral of a function of the state along the whole path of a birth–death chain absorbed at $0$. It asks for all the moments of that path integral in terms of the chain's expected sojourn times.

**Setting.** Let $(Z(t))_{t \ge 0}$ be a continuous-time birth–death chain on $\{0, \dots, N\}$, absorbed at $0$. Its birth rates are $\lambda_j$, the rates of the transitions $j \to j+1$, and its death rates are $\mu_j$, the rates of the transitions $j \to j-1$. These rates satisfy $\lambda_0 = \lambda_N = 0$, $\lambda_j \ge 0$ for $1 \le j \le N-1$, $\mu_0 = 0$ and $\mu_j > 0$ for $1 \le j \le N$. Let $f : \{0, \dots, N\} \to [0, \infty)$ satisfy $f(0) = 0$. For $i \in \{1, \dots, N\}$, $\mathcal{I}_i(f)$ denotes the path integral of $f$ along the chain started from $Z(0) = i$. For $i, j \in \{1, \dots, N\}$, $\zeta_{ij}$ is the expected sojourn time in $j$ from $i$, that is, the expected total time $Z$ spends in state $j$ before absorption at $0$ when $Z(0) = i$. This time equals $\zeta_{ij} = \sum_{\ell=1}^{\min\{i,j\}}\eta_{\ell j}$ with $\eta_{\ell j} = \frac{\lambda_\ell\cdots\lambda_{j-1}}{\mu_\ell\cdots\mu_j}$, where an empty product equals $1$.

**Proposition.** For every $m \ge 1$ and every $i \in \{1, \dots, N\}$, for a path integral $\mathcal{I}_i(f) = \int_0^\infty f(Z(t))\,dt$,
$$\mathbb{E}\big[\mathcal{I}_i(f)^m\big] = m!\sum_{j_1,\dots,j_m = 1}^N \zeta_{ij_1}\zeta_{j_1j_2}\cdots\zeta_{j_{m-1}j_m}\,f(j_1)\cdots f(j_m).$$

## Depends on

- [Expected sojourn times before absorption](expected-sojourn-times-before-absorption.md)

## Proof depends on

- [Expected sojourn times before absorption](expected-sojourn-times-before-absorption.md)

## Proof idea

The moment formula follows from the strong Markov property: the $m$-th moment of an additive functional is obtained by ordering the $m$ visit times and using expected sojourn times between successive visited states.

## Sources

- J. Y. Wakano, H. Ohtsuki, Y. Kobayashi and E. Baake, "Evolving genealogies in cultural evolution, the descendant process, and the number of cultural traits", Theoretical Population Biology 168 (2026), 1–18, <https://doi.org/10.1016/j.tpb.2025.12.003>. Numbering as in the preprint arXiv:2505.08677v2, <https://arxiv.org/abs/2505.08677v2>: Section 3.1 (m-th moment formula) and Appendix B (its derivation).
