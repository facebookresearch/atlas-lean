# Kantorovich lifting and Ferns–Panangaden–Precup bisimulation operator

The Ferns–Panangaden–Precup operator maps a bounded pseudometric $d$ on an MDP state space to a new pseudometric combining reward discrepancy and the $1$-Wasserstein (Kantorovich) distance between transition laws.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite Markov decision process with finite nonempty sets $S$ and $A$, and let $\Delta_R = \max_{s, t, a} |r(s, a) - r(t, a)|$. Fix weighting constants $c_R > 0$ and $c_T \in (0, 1)$, and set $M_0 = \frac{c_R \Delta_R}{1 - c_T}$ (with $1 - c_T > 0$).

Let $\mathfrak{M}(S)$ denote the space of bounded pseudometrics $d : S \times S \to [0, M_0]$ on $S$ (satisfying $d(s, s) = 0$, $d(s, t) = d(t, s)$, and $d(s, u) \le d(s, t) + d(t, u)$), equipped with the supremum distance $\|d - d'\|_\infty = \max_{s, t \in S} |d(s, t) - d'(s, t)|$. For any $d \in \mathfrak{M}(S)$ and any two distributions $\mu, \nu \in \Delta(S)$, the **Kantorovich lifting** is the $1$-Wasserstein distance with ground cost $d$:

$$
T_K(d)(\mu, \nu) = W_{1, d}(\mu, \nu) = \inf_{\pi \in \Pi(\mu, \nu)} \sum_{u, v \in S} d(u, v)\, \pi(u, v) = \sup_{\|f\|_{\operatorname{Lip}(d)} \le 1} \left(\sum_{u \in S} f(u)\, \mu(u) - \sum_{v \in S} f(v)\, \nu(v)\right).
$$

The **Ferns–Panangaden–Precup bisimulation operator** $F : \mathfrak{M}(S) \to \mathfrak{M}(S)$ is defined by

$$
F(d)(s, t) = \max_{a \in A} \Bigl(c_R \,|r(s, a) - r(t, a)| + c_T\, T_K(d)\bigl(P(\cdot \mid s, a),\, P(\cdot \mid t, a)\bigr)\Bigr).
$$

## Depends on

- [Probabilistic bisimulation equivalence on Markov decision processes](mdp-probabilistic-bisimulation-equivalence.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Proof depends on

- [Probabilistic bisimulation equivalence on Markov decision processes](mdp-probabilistic-bisimulation-equivalence.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- N. Ferns, P. Panangaden, and D. Precup, *Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40(6) (2011), 1662–1714, Section 3 (Definition 3.11 and Kantorovich lifting). <https://doi.org/10.1137/10080484X>
