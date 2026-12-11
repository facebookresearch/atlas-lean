# Single-jump log-likelihood splitting for semi-Markov densities

Integrating the log-ratio of two transition-time densities over all positive waiting times splits into the log-ratio of their jump probabilities plus the Kullback–Leibler divergence between their conditional waiting-time densities.

**Setting.** Work in a [finite-state semi-Markov jump process](finite-state-semi-markov-jump-process.md) with transition-time densities $\psi_{\beta\alpha}(t)$, jump probabilities $p_{\beta\alpha} = \int_0^\infty \psi_{\beta\alpha}(t)\,dt$, and conditional waiting-time densities $\psi(t\mid\alpha\to\beta)=\psi_{\beta\alpha}(t)/p_{\beta\alpha}$. Fix two allowed transitions $u \to v$ ($p_{v u} > 0$) and $w \to z$ ($p_{z w} > 0$) whose conditional waiting-time Kullback–Leibler divergence

$$
D\big[\psi(\cdot \mid u \to v) \,\big\|\, \psi(\cdot \mid w \to z)\big]
$$

is finite.

**Lemma.**

$$
\int_0^\infty \psi_{v u}(t) \ln\frac{\psi_{v u}(t)}{\psi_{z w}(t)}\,dt = p_{v u} \ln\frac{p_{v u}}{p_{z w}} + p_{v u}\,D\big[\psi(\cdot \mid u \to v) \,\big\|\, \psi(\cdot \mid w \to z)\big].
$$

## Depends on

- [Finite-state semi-Markov jump process and trajectory relative entropy](finite-state-semi-markov-jump-process.md)

## Proof depends on

- [Finite-state semi-Markov jump process and trajectory relative entropy](finite-state-semi-markov-jump-process.md)

## Remarks

Taking $(u \to v) = (\beta \to \mu)$ and $(w \to z) = (\tilde\beta \to \tilde\alpha)$ gives Eq. (42) of the source for first-order semi-Markov trajectories; taking $(u \to v) = (\alpha \to \beta)$ and $(w \to z) = (\tilde\beta \to \tilde\alpha)$ gives the corresponding step for second-order trajectories (Eq. (50)).

## Proof sketch

Substitute the factorizations

$$
\psi_{v u}(t) = p_{v u}\,\psi(t \mid u \to v), \qquad \psi_{z w}(t) = p_{z w}\,\psi(t \mid w \to z),
$$

split the logarithm into

$$
\ln\frac{\psi_{v u}(t)}{\psi_{z w}(t)} = \ln\frac{p_{v u}}{p_{z w}} + \ln\frac{\psi(t \mid u \to v)}{\psi(t \mid w \to z)},
$$

and integrate over $t \in (0, \infty)$ using $\int_0^\infty \psi(t \mid u \to v)\,dt = 1$.

## Sources

- I. A. Martínez, G. Bisker, J. M. Horowitz and J. M. R. Parrondo, "Inferring broken detailed balance in the absence of observable currents", *Nature Communications* 10(1) (2019), 3542, <https://doi.org/10.1038/s41467-019-11051-w> (open-access text in PMC6684597): Methods, sections "Irreversibility in semi-Markov processes" (Eq. (42)) and "Second-order semi-Markov processes" (Eq. (50)).
