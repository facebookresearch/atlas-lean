# Hubs of degree n^α, α < 1/2, need log n/log log n traces

This page asks how many independent cascade traces of a susceptible–infected (SI) epidemic on an unknown tree are needed to locate a single super-spreader of degree $n^\alpha$ with $\alpha$ below $1/2$. It also asks how this number compares with the number of traces needed to learn the whole tree.

**Model.** An unknown connected graph $G$ on $n$ vertices carries a susceptible–infected (SI) cascade: starting from one source $v_0$, a susceptible vertex $v$ becomes infected at rate $\lambda\,|\mathcal N(v) \cap \mathcal C(t)|$, where $\lambda > 0$ is the interaction rate, $\mathcal N(v)$ is the set of neighbors of $v$ and $\mathcal C(t)$ is the infected set at time $t$, with $\mathcal C(0) = \{v_0\}$ (equivalently first-passage percolation with $\mathrm{Exp}(\lambda)$ edge weights). A *cascade trace* is the list $\mathbf T = \{(v, T(v))\}_{v \in V}$ of infection times, where $V$ is the vertex set of $G$ and $T(v)$ is the time at which $v$ becomes infected. One observes $K$ independent traces $\mathbf T_1, \dots, \mathbf T_K$ from sources $v_{0,1}, \dots, v_{0,K}$. An *estimator* is any function of the observed traces that outputs a set of vertices.

**Graph class.** The graph class $\mathcal G(n,m,d,D)$ consists of connected $n$-vertex graphs with at most $m$ vertices of degree at least $D$ (the super-spreaders $\mathrm{HD}(G)$) and all other degrees at most $d$. Assume $m$ constant, $d = n^{o(1)}$ and $D = n^\alpha$, $\alpha \in (0,1)$. Here $o(1)$ denotes a quantity that tends to $0$ as $n \to \infty$, and $\log$ is the natural logarithm. A tree is a connected graph without cycles. With $m = 1$, an estimator identifies the super-spreader when its output equals $\mathrm{HD}(G)$. When the tree and the sources are drawn from a distribution, the probability is over that draw and the $K$ cascades.

**Theorem.** Fix $\epsilon > 0$ and $\alpha \in (0, 1/2)$, with $D = n^\alpha$, $d \ge \log^2 n$ and $m = 1$. If $K \le \frac{1 - 2\alpha - \epsilon}{5}\cdot\frac{\log n}{\log\log n}$, there is a distribution over trees in $\mathcal G(n,1,d,D)$ and sources under which every estimator identifies the super-spreader with probability $o(1)$.

Since $C\log n$ traces, for some universal constant $C > 0$, suffice to reconstruct any tree exactly (Abrahao–Chierichetti–Kleinberg–Panconesi), finding hubs of degree below $\sqrt n$ is, up to a $\log\log n$ factor, as hard as learning the whole tree. The regime $\alpha \in [1/2, 3/4]$ is open.

## Expansion

For $\alpha < 1/2$ the burst from a hub is masked by the fluctuations of the bulk, and the lower bound builds trees where a hub and a decoy are statistically indistinguishable unless roughly $\log n/\log\log n$ traces are seen.

## Sources

- Elchanan Mossel and Anirudh Sridhar, "Finding Super-spreaders in Network Cascades", Proceedings of Thirty Seventh Conference on Learning Theory, Proceedings of Machine Learning Research 247 (2024), 3874–3914, <https://proceedings.mlr.press/v247/mossel24a.html>; numbering as in arXiv:2403.03205: Section 1, second main theorem (the impossibility theorem for $\alpha < 1/2$).
