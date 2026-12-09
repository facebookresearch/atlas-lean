# Global tail bound for the local motif statistic

This page asks how to test, across a whole random network at once, whether a pattern has a theme of surprisingly large order at some position. Testing every position separately would raise a multiple-testing problem, so the page uses one statistic that is maximized over all positions.

**Setting.** Let $G$ be a random (directed) graph on $n$ vertices with independent edges whose probabilities are given by the model (e.g. a mixture or degree-based model). Fix a pattern $m$ on $k$ vertices, a **deletion class** $C$ of $m$ (an orbit of its automorphism group) and the **subpattern** $m'$ obtained by deleting a vertex of $C$. For a position $U$ (an ordered vertex set), $G[U]$ denotes the subgraph of $G$ induced by $U$, and $G[U] \cong m'$ means that this subgraph is isomorphic to $m'$. For a position $U$ with $G[U] \cong m'$, let $N_U$ be the number of vertices $v \notin U$ such that $G[U \cup \{v\}] \cong m$ with $v$ playing the role of $C$ (the order of the $(m,C)$-**theme** at $U$); $N_U = 0$ when $G[U] \not\cong m'$. For each $v \notin U$, let $I_U^v$ be the indicator that $G[U \cup \{v\}] \cong m$ with $v$ playing the role of $C$. Given $G[U] \cong m'$, the indicators $I_U^v$ are independent with probabilities $p_U^v$; set $\lambda_U = \sum_{v\notin U}p_U^v = \mathbb E[N_U \mid G[U] \cong m']$ and $\Delta_U = (N_U - \lambda_U)/\lambda_U$. For $\lambda > 0$, let $t_\lambda = 1 + \frac{1}{4\pi\lambda}\big(1 + \sqrt{1 + 16\pi\lambda}\big)$ and

$$h(\lambda,t) = \begin{cases} 1, & t \le t_\lambda,\\ \dfrac{\sqrt{t+1}}{\sqrt{2\pi\lambda}\,(t-1)}, & t > t_\lambda.\end{cases}$$

**Theorem.** Let $g(\lambda,t) = \lambda((1+t)\ln(1+t) - t) - \ln h(\lambda,t)$, an increasing bijection of $(0,\infty)$ in $t$ with $g(\lambda,t) \sim \lambda t\ln t$. If $N(m')$ is the total number of occurrences of $m'$ in $G$, then for every $t > 0$

$$\mathbb P\Big(\max_U g(\lambda_U, \Delta_U) \ge t\Big) \le \mathbb E[N(m')]\,e^{-t}.$$

Thus $\max_U g(\lambda_U,\Delta_U)$ is a single test statistic for a **local motif** (a theme of surprisingly large order somewhere in the network) whose $p$-value is bounded without simulation.

## Proof sketch

Transforming by $g$ makes every position's tail at most $e^{-t}$ times the probability that $U$ hosts the subpattern. A union bound over positions then costs exactly the expected number of subpattern occurrences, which solves the multiple-testing problem. In regulatory networks this detects, e.g., transcription factor pairs that jointly regulate unusually many targets.

## Sources

- Etienne Birmelé, "Detecting local network motifs", *Electronic Journal of Statistics* 6 (2012), 908–933, <https://doi.org/10.1214/12-ejs698>. Preprint version: arXiv:1007.1410 (2010), Theorem 2.2, <https://doi.org/10.48550/arXiv.1007.1410>.
