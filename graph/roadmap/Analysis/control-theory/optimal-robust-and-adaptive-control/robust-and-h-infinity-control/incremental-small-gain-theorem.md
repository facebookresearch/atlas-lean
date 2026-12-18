# Incremental small-gain theorem

Let $X$ be a Banach space and let $G, K : X \to X$ be maps, not necessarily linear, that are Lipschitz with constants $\gamma_G$ and $\gamma_K$: $\|G(x) - G(x')\| \le \gamma_G\|x - x'\|$, and likewise for $K$. If $\gamma_G\gamma_K < 1$, then for every reference $r \in X$ the feedback equations

$$e = r - K(y), \qquad y = G(e)$$

have exactly one solution $(e, y)$, and the closed-loop maps $r \mapsto e$ and $r \mapsto y$ are Lipschitz with constants $1/(1 - \gamma_G\gamma_K)$ and $\gamma_G/(1 - \gamma_G\gamma_K)$. If, in addition, $X$ carries truncations $P_t$ as in the linear small-gain page, and $G$ and $K$ are causal ($P_t G = P_t G P_t$), then the closed-loop maps are causal.

## Background

- [Small-gain inverse for causal bounded operators](small-gain-inverse-for-causal-bounded-operators.md): the linear case, with the Neumann-series inverse

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021 (electronic edition v3.0i, <http://fbsbook.org>), Section 10.5, Theorem 10.4 (small gain theorem, p. 10-24): a feedback interconnection of input/output stable systems with gains $\gamma_1\gamma_2 < 1$ is input/output stable with gain $\gamma_1/(1 - \gamma_1\gamma_2)$.
