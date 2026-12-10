# Upper bound on the existence constant

In the setting of [geometric bounds on news responses](geometric-bounds-on-news-responses.md), assume its part 2 hypotheses, with $\phi_F, \phi_G \in (0, 1)$,
$\mathcal C_F$, $\mathcal C_G$ and $\mathcal D$ as there. For all $t, k \ge 1$ let $M_{t,k}$ be the first entry of $x^{(k)}_t - \mu$, which does not depend on the horizon, and define the
source's existence constant

$$\varsigma = \sup_{y\in[0,1]^{\mathbb N_+}}\ \inf_{t\ge1}\ \sum_{k\ge1}M_{t,k}y_k .$$

1. *Diagonal limits.* For every $j \in \mathbb Z$ the limit $d_j = \lim_{\tau\to\infty}M_{\tau,\tau+j}$ exists, and for all $t, k \ge 1$

    $$|M_{t,k} - d_{k-t}| \le \mathcal D\frac{\phi_F^t\phi_G^k}{1 - \phi_F\phi_G} .$$

    The series defining $\varsigma$ converge absolutely.

2. *Upper bound.* Suppose moreover that there are $c \ge 0$ and $\phi_H \in (0, 1)$ with $|d_j| \le c\,\phi_H^j$ for all $j \ge 1$. Then for every $T \ge 1$, $\varsigma \le \bar\varsigma_T$, where

    $$\bar\varsigma_T = \max_{y\in[0,1]^T}\ \min_{t=1,\dots,T}\Bigl[\sum_{k=1}^TM_{t,k}y_k + \frac{c\,\phi_H^{T+1-t}}{1 - \phi_H} + \mathcal D\frac{\phi_F^t\phi_G^{T+1}}{(1 - \phi_F\phi_G)(1 - \phi_G)}\Bigr] .$$

3. If $M_{1:T,1:T}$ is an [S-matrix](linear-complementarity-problem.md), then $\bar\varsigma_T > 0$.

*Proof.*

- *Part 1.* By part 1 of the linked page, with $i = t - j$, writing $e_i^{(m)}$ for the first entry of $-F^i(B + CF)^{-1}G^{i+m}I_{\cdot,1}$,

    $$M_{t,k} = \sum_{i=\max\{0,\,t-k\}}^{t-1}e_i^{(k-t)},\qquad |e_i^{(m)}| \le \mathcal D\phi_F^i\phi_G^{i+m}\quad(i + m \ge 0) .$$

    For fixed $m = k - t$ the partial sums converge as $t \to \infty$, so $d_m = \sum_{i\ge\max\{0,-m\}}e_i^{(m)}$, and the tail from $i = t$ is bounded by $\mathcal D\phi_F^t\phi_G^k/(1 - \phi_F\phi_G)$.
    With $m_0 = \min\{t, k\}$, part 2 of the linked page gives

    $$|M_{t,k}| \le \mathcal D\frac{\phi_F^{t-m_0}\phi_G^{k-m_0}}{1 - \phi_F\phi_G},$$

    which is summable in $k$ for fixed $t$.

- *Part 2.* Fix $y \in [0, 1]^{\mathbb N_+}$ and $T$. For $t \le T < k$, part 1 and the hypothesis give

    $$|M_{t,k}| \le c\,\phi_H^{k-t} + \mathcal D\frac{\phi_F^t\phi_G^k}{1 - \phi_F\phi_G},$$

    and summing over $k > T$ bounds $\sum_{k>T}M_{t,k}y_k$ by the last two terms in the bracket. So the infimum over $t \ge 1$ is at most the minimum over
    $t \le T$ of the bracket at $(y_1, \dots, y_T)$, which is at most $\bar\varsigma_T$; the maximum exists because the bracket is continuous on the compact cube.

- *Part 3.* If $z > 0$ and $M_{1:T,1:T}z \gg 0$, then $y = z/\max_kz_k \in [0, 1]^T$ makes every $\sum_kM_{t,k}y_k$ positive, and the other two terms are nonnegative. $\square$

The source derives these bounds in its online Appendix H.4, within the proof of its Proposition 2, with $c = \mathcal C_{H,\phi_H}\lVert d_0\rVert_2$ obtained from its Lemma 4,
which represents the diagonal limits through the solution of a time-reversed system; here the geometric decay of $d_j$ is a hypothesis. The
source's lower bound on $\varsigma$ is not stated here. The proof is this page's own.

## Depends on

- [Geometric bounds on news responses](geometric-bounds-on-news-responses.md)
- [Linear complementarity problem](linear-complementarity-problem.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Section 4.4, the definition of $\varsigma$ before Proposition 2 (manuscript p.25), and from the author-hosted online appendix accompanying it, Appendix H.4 (appendix pp.66–70).
