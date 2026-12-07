# Hubs of degree n^α, α > 3/4, are found from O(1) traces

This page asks how many independent cascade traces of a susceptible–infected (SI) epidemic on an unknown graph are needed to locate its few super-spreaders when they have degree $n^\alpha$ with $\alpha$ above $3/4$. It also asks whether that number can stay bounded as the graph size $n$ grows.

**Model.** An unknown connected graph $G$ on $n$ vertices carries a susceptible–infected (SI) cascade: starting from one source $v_0$, a susceptible vertex $v$ becomes infected at rate $\lambda\,|\mathcal N(v) \cap \mathcal C(t)|$, where $\lambda > 0$ is the interaction rate, $\mathcal N(v)$ is the set of neighbors of $v$ and $\mathcal C(t)$ is the infected set at time $t$, with $\mathcal C(0) = \{v_0\}$ (equivalently first-passage percolation with $\mathrm{Exp}(\lambda)$ edge weights). A *cascade trace* is the list $\mathbf T = \{(v, T(v))\}_{v \in V}$ of infection times, where $V$ is the vertex set of $G$ and $T(v)$ is the time at which $v$ becomes infected. One observes $K$ independent traces $\mathbf T_1, \dots, \mathbf T_K$ from sources $v_{0,1}, \dots, v_{0,K}$ (arbitrary or adversarial), and $\mathbb P$ denotes probability over these $K$ cascades. An *estimator* is any function of the observed traces that outputs a set of vertices.

**Graph class.** The graph class $\mathcal G(n,m,d,D)$ consists of connected $n$-vertex graphs with at most $m$ vertices of degree at least $D$ (the super-spreaders $\mathrm{HD}(G)$) and all other degrees at most $d$. Assume $m$ constant, $d = n^{o(1)}$ and $D = n^\alpha$, $\alpha \in (0,1)$. Here $o(1)$ denotes a quantity that tends to $0$ as $n \to \infty$.

**Theorem.** If $\alpha \in (3/4, 1)$ and $K > \frac{1}{\alpha - 3/4}$, there is an estimator $\widehat{\mathrm{HD}}$ such that for every $G \in \mathcal G(n,m,d,n^\alpha)$ and every choice of sources, $\mathbb{P}\big(\widehat{\mathrm{HD}}(\mathbf T_1, \dots, \mathbf T_K) = \mathrm{HD}(G)\big) = 1 - o(1)$: a **constant** number of cascades suffices.

The regime $\alpha \in [1/2, 3/4]$ is open.

## Expansion

Once a hub of degree $n^\alpha$ is infected, it infects its neighbors at total rate $\lambda n^\alpha$, so the infection curve $I(t)$ bends sharply upward right after the hub's infection time. Here $I(t) = |\mathcal C(t)|$ is the number of infected vertices at time $t$. A second-derivative test on the empirical infection curve locates that time from a single cascade, to precision fine enough when $\alpha > 3/4$. Vertices infected in the short window after that time are mostly the hub's neighbors, and the hub is the vertex consistently infected just before such bursts across the $K$ traces. The condition $K > 1/(\alpha - 3/4)$ makes false candidates surviving all $K$ windows unlikely.

## Sources

- Elchanan Mossel and Anirudh Sridhar, "Finding Super-spreaders in Network Cascades", Proceedings of Thirty Seventh Conference on Learning Theory, Proceedings of Machine Learning Research 247 (2024), 3874–3914, <https://proceedings.mlr.press/v247/mossel24a.html>; numbering as in arXiv:2403.03205: Section 1, first main theorem (the possibility theorem for $\alpha > 3/4$).
