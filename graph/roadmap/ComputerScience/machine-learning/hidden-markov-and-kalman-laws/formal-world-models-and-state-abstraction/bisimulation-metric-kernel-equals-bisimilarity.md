# Zero-distance kernel of the bisimulation metric equals MDP bisimilarity

Two states of a finite Markov decision process have zero Ferns–Panangaden–Precup bisimulation distance if and only if they are probabilistically bisimilar.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite Markov decision process, let $c_R > 0$ and $c_T \in (0, 1)$, and let $d_\sim \in \mathfrak{M}(S)$ be the unique fixed point of the Ferns–Panangaden–Precup bisimulation operator.

Then for all states $s, t \in S$,

$$
d_\sim(s, t) = 0 \iff s \sim t,
$$

where $\sim$ is the largest probabilistic bisimulation relation on $\mathcal{M}$.

**Proof outline.** Define $K = \{(s, t) \in S \times S : d_\sim(s, t) = 0\}$. Because $d_\sim$ is a pseudometric, $K$ is an equivalence relation. If $(s, t) \in K$, then $F(d_\sim)(s, t) = 0$ forces $r(s, a) = r(t, a)$ (since $c_R > 0$) and $W_{1, d_\sim}(P(\cdot \mid s, a), P(\cdot \mid t, a)) = 0$ (since $c_T > 0$) for every $a \in A$; vanishing Kantorovich distance with ground cost $d_\sim$ means an optimal coupling concentrates on $K$, so $P(C \mid s, a) = P(C \mid t, a)$ for every $K$-equivalence class $C$. Hence $K$ is a probabilistic bisimulation, so $K \subseteq {\sim}$. Conversely, the discrete pseudometric $\rho_\sim(s, t) = M_0 \mathbf{1}_{s \not\sim t}$ satisfies $F(\rho_\sim)(s, t) = 0$ whenever $s \sim t$ and $F(\rho_\sim)(s, t) \le c_R \Delta_R + c_T M_0 = M_0 = \rho_\sim(s, t)$ whenever $s \not\sim t$, so $F(\rho_\sim) \le \rho_\sim$ everywhere; monotonicity from $d_0 \equiv 0 \le \rho_\sim$ yields $d_k \le \rho_\sim$ for all $k$, hence $d_\sim \le \rho_\sim$ and ${\sim} \subseteq K$.

## Depends on

- [Probabilistic bisimulation equivalence on Markov decision processes](mdp-probabilistic-bisimulation-equivalence.md)
- [Existence and uniqueness of the Ferns–Panangaden–Precup bisimulation metric](bisimulation-operator-banach-fixed-point.md)

## Proof depends on

- [Probabilistic bisimulation equivalence on Markov decision processes](mdp-probabilistic-bisimulation-equivalence.md)
- [Existence and uniqueness of the Ferns–Panangaden–Precup bisimulation metric](bisimulation-operator-banach-fixed-point.md)

## Sources

- N. Ferns, P. Panangaden, and D. Precup, *Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40(6) (2011), 1662–1714, Theorem 3.14. <https://doi.org/10.1137/10080484X>
