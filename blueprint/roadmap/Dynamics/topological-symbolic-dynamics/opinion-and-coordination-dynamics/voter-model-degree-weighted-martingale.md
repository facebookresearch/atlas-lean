# Degree-weighted martingale of the finite-graph voter model

On a finite connected undirected simple graph $G = (V, E)$ with $|V| \ge 2$ and vertex degrees $d_v \ge 1$, consider the binary voter model where each vertex copies a uniformly random neighbor at rate $1$ ($p(x, y) = \mathbf{1}_{\{x, y\} \in E} / d_x$). Then the degree-weighted active fraction $M_t = \frac{\sum_{v \in V} d_v \eta_t(v)}{\sum_{v \in V} d_v}$ is a bounded martingale.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, so every vertex $v \in V$ has degree $d_v = |N_G(v)| \ge 1$ and $D = \sum_{v \in V} d_v = 2|E| > 0$. Let $(\eta_t)_{t \ge 0}$ be the continuous-time binary voter model on $\{0, 1\}^V$ with copying rates $p(x, y) = 1 / d_x$ for $\{x, y\} \in E$ and $p(x, y) = 0$ otherwise. Define the **degree-weighted magnetization**

$$
M_t = \frac{1}{D} \sum_{v \in V} d_v\, \eta_t(v) \in [0, 1].
$$

Then $(M_t)_{t \ge 0}$ is a bounded martingale with respect to the natural filtration $(\mathcal{F}_t)_{t \ge 0}$ of $(\eta_t)$: for all $0 \le s \le t$, $\mathbb{E}[M_t \mid \mathcal{F}_s] = M_s$ almost surely. In particular, $\mathbb{E}[M_t] = M_0$ for all $t \ge 0$. (By contrast, the unweighted fraction $\frac{1}{|V|}\sum_{v \in V} \eta_t(v)$ is a martingale for every initial configuration if and only if $G$ is regular.)

## Proof idea

The infinitesimal generator $\mathcal{L}$ of $(\eta_t)$ acts on $f : \{0, 1\}^V \to \mathbb{R}$ by

$$
(\mathcal{L}f)(\eta) = \sum_{x \in V} \sum_{y \in N_G(x)} \frac{1}{d_x} \bigl(f(\eta^{x \leftarrow y}) - f(\eta)\bigr),
$$

where $\eta^{x \leftarrow y}$ replaces $\eta(x)$ by $\eta(y)$. Applying $\mathcal{L}$ to $M(\eta) = \frac{1}{D}\sum_{v \in V} d_v \eta(v)$ cancels the factor $d_x$ in every term:

$$
(\mathcal{L} M)(\eta) = \frac{1}{D} \sum_{x \in V} \sum_{y \in N_G(x)} d_x \cdot \frac{1}{d_x} \bigl(\eta(y) - \eta(x)\bigr) = \frac{1}{D} \sum_{x \in V} \sum_{y \in N_G(x)} \bigl(\eta(y) - \eta(x)\bigr) = 0,
$$

because every undirected edge $\{x, y\} \in E$ contributes both $(\eta(y) - \eta(x))$ and $(\eta(x) - \eta(y))$. Since $M$ is bounded and $\mathcal{L} M \equiv 0$, Dynkin's formula for finite-state continuous-time Markov chains establishes that $(M_t)_{t \ge 0}$ is a martingale.

## Depends on

- [Finite voter-model duality with coalescing random walks](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)

## Proof depends on

- [Finite voter-model duality with coalescing random walks](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)

## Sources

- Y. Hassin and D. Peleg, ["Distributed probabilistic polling and applications to proportionate agreement"](https://doi.org/10.1006/inco.2001.3088), *Information and Computation* 171 (2001), no. 2, 248–268 (discrete-time degree-weighted conservation; the continuous-time generator derivation for $p(x, y) = 1/d_x$ is given directly on this page).
- V. Sood and S. Redner, ["Voter model on heterogeneous graphs"](https://doi.org/10.1103/PhysRevLett.94.178701), *Physical Review Letters* 94 (2005), no. 17, 178701 (heterogeneous-graph fixation analysis and complete bipartite exact case).
