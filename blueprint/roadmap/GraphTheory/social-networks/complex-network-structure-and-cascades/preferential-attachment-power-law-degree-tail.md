# Power-law degree tail of preferential attachment

In the Bollobás–Riordan–Spencer–Tusnády preferential attachment process $G_m^{(t)}$ with fixed integer $m \ge 1$, the fraction of vertices of degree $k \ge m$ converges in probability as $t \to \infty$ to the exact power-law distribution $p_k = \frac{2m(m+1)}{k(k+1)(k+2)}$, which has asymptotic tail $2m(m + 1) k^{-3}$.

## Statement

Fix an integer $m \ge 1$, and for each $t \ge 1$ and $k \ge m$ let $N_k(t)$ denote the number of vertices of total degree $k$ in $G_m^{(t)}$. Define

$$
p_k = \frac{2m(m + 1)}{k(k + 1)(k + 2)} \qquad (k \in \mathbb{Z},\; k \ge m),
$$

and $p_k = 0$ for $k < m$, so that $p_k \sim 2m(m+1) k^{-3}$ as $k \to \infty$. Then, for every fixed $\varepsilon > 0$,

$$
\mathbb{P}\left(\forall k \in [m, m + t^{1/15}],\; (1 - \varepsilon) p_k \le \frac{N_k(t)}{t} \le (1 + \varepsilon) p_k\right) \to 1 \qquad (t \to \infty).
$$

In particular, for every fixed integer $k \ge m$, $N_k(t) / t \xrightarrow{\mathbb{P}} p_k$ as $t \to \infty$ (converting the source's in-degree index $d = k - m \in [0, t^{1/15}]$ to total degree $k$).

## Proof idea

The normalization $\sum_{k=m}^\infty p_k = 1$ follows by telescoping $\frac{2}{k(k+1)(k+2)} = \frac{1}{k(k+1)} - \frac{1}{(k+1)(k+2)}$, and similarly

$$
\sum_{k=m}^\infty k p_k = 2m(m + 1) \sum_{k=m}^\infty \frac{1}{(k + 1)(k + 2)} = 2m.
$$

For the stochastic limit, derive the master recurrence for $\mathbb{E}[N_k(t)]$ from the sequential attachment probabilities of $G_1^{(mt)}$ to show $\mathbb{E}[N_k(t)] = p_k t + O(1)$, then apply the Azuma–Hoeffding martingale concentration inequality to the Doob exposure martingale $M_s = \mathbb{E}[N_k(t) \mid G_1^{(s)}]$ ($0 \le s \le mt$), whose bounded increments $|M_s - M_{s-1}| \le 2$ give exponential concentration around the expectation uniformly up to $k \le t^{1/15}$.

## Depends on

- [Barabási–Albert preferential attachment model](barabasi-albert-preferential-attachment-model.md)

## Proof depends on

- [Barabási–Albert preferential attachment model](barabasi-albert-preferential-attachment-model.md)

## Expansion

Derived here, not stated by the cited sources: $(p_k)_{k \ge 0}$ is a probability distribution on $\mathbb{Z}_{\ge 0}$ with mean $\sum_{k=m}^\infty k p_k = 2m$ and infinite second moment $\sum_{k=m}^\infty k^2 p_k = \infty$ (the proof idea gives the telescoping sums).

## Sources

- B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, ["The degree sequence of a scale-free random graph process"](https://doi.org/10.1002/rsa.1009), *Random Structures & Algorithms* 18 (2001), no. 3, 279–290, Theorem 1.
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Chapter 8.
