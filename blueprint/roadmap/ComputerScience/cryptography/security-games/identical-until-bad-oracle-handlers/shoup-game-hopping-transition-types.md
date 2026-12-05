# Composition of game-hopping transitions with resource accounting

Any finite sequence of cryptographic games linked by bridging, failure-event, or computational indistinguishability transitions bounds the endpoint advantage by the sum of the per-hop bad-event and reduction advantages.

Let $G_0, G_1, \dots, G_k$ ($k \ge 1$) be security games interacting with an adversary $\mathcal{A}$ whose runtime is at most $T$ and oracle query budget is at most $q$. Suppose each adjacent pair $(G_{i-1}, G_i)$ ($1 \le i \le k$) is justified by one of three code-based transitions:

- **Bridging transition**: $G_{i-1}$ and $G_i$ induce identical joint output distributions on $\mathcal{A}$'s view, so $\varepsilon_i = 0$;
- **Failure-event (identical-until-bad) transition**: $G_{i-1}$ and $G_i$ are identical until a monotone flag $\mathsf{bad}_i$ is set, with $\varepsilon_i = \Pr[\mathsf{bad}_i \text{ set in } G_i]$;
- **Indistinguishability transition**: there is an explicit reduction $\mathcal{B}_i$ running in time at most $T + t_i$ against a primitive or assumption $P_i$ whose distinguishing advantage $\varepsilon_i = \mathrm{Adv}^{P_i}(\mathcal{B}_i)$ bounds $|\Pr[G_{i-1}(\mathcal{A}) = 1] - \Pr[G_i(\mathcal{A}) = 1]|$.

**Theorem (Bellare–Rogaway; Shoup).** The endpoint winning probabilities satisfy

$$
\bigl|\Pr[G_0(\mathcal{A}) = 1] - \Pr[G_k(\mathcal{A}) = 1]\bigr| \le \sum_{i=1}^k \varepsilon_i.
$$

In particular, if $k$ is constant (independent of $\lambda$) and every $\varepsilon_i$ is negligible, or if $k = \mathrm{poly}(\lambda)$ and a single uniform negligible bound $\varepsilon(\lambda)$ bounds every $\varepsilon_i(\lambda)$ (for instance via a single reduction sampling a uniform hop index), then $G_0$ and $G_k$ are computationally indistinguishable.

## Proof sketch

Apply the triangle inequality iteratively across $i = 1, \dots, k$ (using the hybrid sum bound). For each bridging hop the term vanishes identically; for each identical-until-bad hop the fundamental lemma for stateful oracle handlers bounds $|\Pr[G_{i-1} = 1] - \Pr[G_i = 1]| \le \Pr[\mathsf{bad}_i]$; and for each indistinguishability hop the hypothesis bounds the difference by $\mathrm{Adv}^{P_i}(\mathcal{B}_i)$. Summing over $1 \le i \le k$ gives the concrete bound.

## Depends on

- [Distinguishing advantage](../games-and-advantages/advantage.md)
- [Stateful oracle handlers that are identical until bad](identical-until-bad-handlers.md)
- [Fundamental lemma of game playing for stateful oracle handlers](fundamental-lemma-for-stateful-handlers.md)

## Proof depends on

- [Triangle inequality](../games-and-advantages/advantage-triangle.md)
- [Hybrid argument](../games-and-advantages/advantage-le-sum.md)
- [The difference lemma](../games-and-advantages/advantage-le-win-prob-of-eq-of-not-bad.md)
- [Fundamental lemma of game playing for stateful oracle handlers](fundamental-lemma-for-stateful-handlers.md)

## Sources

- M. Bellare and P. Rogaway, "The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs", *EUROCRYPT 2006*, LNCS 4004, Section 3 ([DOI 10.1007/11761679_25](https://doi.org/10.1007/11761679_25)).
