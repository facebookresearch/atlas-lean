# Fixation probability of the voter model on finite connected graphs

In the binary voter model on a finite connected undirected simple graph $G = (V, E)$ ($|V| \ge 2$, rates $p(x, y) = \mathbf{1}_{\{x, y\} \in E} / d_x$), the process reaches a unanimous consensus state ($\eta \equiv 0$ or $\eta \equiv 1$) in finite time almost surely. Starting from initial $1$-set $A \subseteq V$, the fixation probability at all-$1$ equals $\frac{\sum_{v \in A} d_v}{\sum_{v \in V} d_v}$.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$ and vertex degrees $d_v \ge 1$. Let $(\eta_t)_{t \ge 0}$ be the continuous-time binary voter model on $\{0, 1\}^V$ with copying rates $p(x, y) = \mathbf{1}_{\{x, y\} \in E} / d_x$, started from deterministic configuration $\eta_0 = \mathbf{1}_A$ ($A \subseteq V$). Let $\tau = \inf\{t \ge 0 : \eta_t \equiv 0 \text{ or } \eta_t \equiv 1\}$ be the consensus absorption time. Then:

1. (**Almost-sure finite-time consensus.**) $\mathbb{P}^{\eta_0}(\tau < \infty) = 1$ (indeed $\mathbb{E}^{\eta_0}[\tau] < \infty$).
2. (**Degree-weighted fixation law.**)

    $$
    \mathbb{P}^{\eta_0}\bigl(\eta_\tau \equiv 1\bigr) = \frac{\sum_{v \in A} d_v}{\sum_{v \in V} d_v} = \frac{1}{2|E|} \sum_{v \in A} d_v.
    $$

In particular, when $G$ is $k$-regular ($k \ge 1$), $\mathbb{P}^{\eta_0}(\eta_\tau \equiv 1) = |A| / |V|$; on a heterogeneous graph, a single initial adopter at a hub of degree $d_v$ has fixation probability proportional to $d_v$.

## Proof idea

By the voter-model duality with coalescing random walks, $\tau$ is bounded above by the time for $|V|$ coalescing simple random walks on the finite connected graph $G$ to coalesce into a single walker, which has finite expectation since $G$ is finite and connected (and every non-consensus state has a positive-probability finite jump sequence to consensus). Applying the optional stopping theorem (or bounded convergence) to the bounded degree-weighted martingale $M_t = \frac{1}{D}\sum_{v \in V} d_v \eta_t(v)$ as $t \to \infty$ yields

$$
\frac{\sum_{v \in A} d_v}{\sum_{v \in V} d_v} = M_0 = \lim_{t \to \infty} \mathbb{E}^{\eta_0}[M_t] = \mathbb{E}^{\eta_0}[M_\tau] = \mathbb{P}^{\eta_0}(\eta_\tau \equiv 1),
$$

since $M_\tau = \mathbf{1}_{\{\eta_\tau \equiv 1\}}$.

## Depends on

- [Degree-weighted martingale of the finite-graph voter model](voter-model-degree-weighted-martingale.md)
- [Finite voter-model duality with coalescing random walks](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)

## Proof depends on

- [Degree-weighted martingale of the finite-graph voter model](voter-model-degree-weighted-martingale.md)
- [Finite voter-model duality with coalescing random walks](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)

## Sources

- Y. Hassin and D. Peleg, ["Distributed probabilistic polling and applications to proportionate agreement"](https://doi.org/10.1006/inco.2001.3088), *Information and Computation* 171 (2001), no. 2, 248–268 (degree-weighted fixation probability on finite connected graphs; continuous-time derivation via optional stopping given directly on this page).
- V. Sood and S. Redner, ["Voter model on heterogeneous graphs"](https://doi.org/10.1103/PhysRevLett.94.178701), *Physical Review Letters* 94 (2005), no. 17, 178701 (exact complete-bipartite case Eq. (3) and heterogeneous-network mean-field analysis).
