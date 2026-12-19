# Exponential success bound for a fixed-radius simplified roadmap

Let $X=(0,1)^d$ with $d\ge 2$, and let the free space $F$ be the closure of an
open subset of $X$. Fix a start $s\in F$, a goal region $T\subseteq F$ open
relative to $F$, and a connection radius $r>0$. Suppose the problem is robustly
feasible: there is a continuous path $\sigma:[0,1]\to F$ of finite total
variation with $\sigma(0)=s$, $\sigma(1)\in\overline T$, and some $\delta>0$
such that the closed Euclidean $\delta$-ball about every $\sigma(t)$ lies in $F$.

Let $G_n=(V_n,E_n)$ be the simplified roadmap on $s$ and $n$ independent
uniform samples from $F$: distinct vertices at distance at most $r$ are joined
when their straight segment lies in $F$. The weaker, per-instance statement is
that for this fixed problem and radius there exist $a>0$ and $n_0\in\mathbb N$
such that, for every $n>n_0$,

$$
\Pr\bigl(\exists v\in V_n\cap T : s\text{ is connected to }v\text{ in }G_n\bigr)>1-e^{-an}.
$$

The graph path must reach the goal itself, not just its closure. If $s\in T$,
the path with no edges already reaches the goal.

## Remarks

The source's claims beyond the statement above. Karaman and Frazzoli
([Theorem 15, p. 17](https://arxiv.org/pdf/1105.1186v1#page=17)) describe $a$ and $n_0$ as
“dependent only on $X_{\mathrm{free}}$ and $X_{\mathrm{goal}}$” ($F$ and $T$ here).

## Depends on

- [Euclidean planning problems with a relatively open goal](../../../not-yet-classified/robust-feasibility/is-kfproblem.md)
- [Robust feasibility for a goal region](../../../not-yet-classified/robust-feasibility/robustly-feasible.md)
- [Fixed-radius simplified probabilistic roadmap](fixed-radius-sprm.md)
- [Reachability of a vertex in the goal](../../../not-yet-classified/robust-feasibility/goal-reached.md)

## Proof depends on

- [Path covers for a fixed-radius roadmap with a sampled goal](sprm-goal-region-cover.md)

## Sources

- S. Karaman and E. Frazzoli, [*Sampling-based algorithms for optimal motion planning*](https://doi.org/10.1177/0278364911406761), *International Journal of Robotics Research* 30(7) (2011), 846–894. [arXiv:1105.1186v1](https://arxiv.org/pdf/1105.1186v1), §2.1, Definition 1; §3.2, Algorithm 2; §4.1, Theorem 15 (attributed to Kavraki, Kolountzakis and Latombe, 1998).
