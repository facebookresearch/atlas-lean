# Tight adaptive reprogramming in the quantum random oracle model

Adaptively reprogramming a quantum random oracle at $R$ inputs drawn from distributions with expected maximum point weights $p_{\max}^{(r)}$ incurs distinguishing advantage bounded by the sum of $\sqrt{\hat{q}_r p_{\max}^{(r)}} + \hat{q}_r p_{\max}^{(r)} / 2$.

Let $X, X', Y$ be finite sets with $|Y| \ge 2$, and let $\mathcal{D}$ be a quantum distinguisher interacting with a quantum random oracle $O : X \to Y$ and issuing $R \ge 1$ adaptive reprogramming queries. Let $q_0, q_1, \dots, q_R \ge 0$ denote the number of quantum queries to $O$ before the first reprogramming instruction, between consecutive reprogramming instructions, and after the $R$-th, with cumulative query count $\hat{q}_r = \sum_{i=0}^{r-1} q_i$ prior to the $r$-th reprogramming. On the $r$-th call to $\mathsf{Reprogram}$, $\mathcal{D}$ specifies a joint distribution $p^{(r)}$ on $X \times X'$ with $X$-marginal $p_X^{(r)}$; the game samples $(x_r, x_r') \leftarrow p^{(r)}$, returns $(x_r, x_r')$ to $\mathcal{D}$, and either leaves $O$ unchanged ($\mathrm{Repro}_0$) or reprograms $O(x_r) := y_r$ to a fresh uniform $y_r \leftarrow Y$ ($\mathrm{Repro}_1$). Define $p_{\max}^{(r)} = \mathbb{E}[\max_{x \in X} p_X^{(r)}(x)]$, where the expectation is over $\mathcal{D}$'s execution up to the $r$-th reprogramming call.

**Theorem (Grilo–Hövelmanns–Hülsing–Majenz, Theorem 1).** The distinguishing advantage between the unchanged and adaptively reprogrammed quantum random oracles satisfies

$$
\bigl|\Pr[\mathrm{Repro}_1^{\mathcal{D}} \Rightarrow 1] - \Pr[\mathrm{Repro}_0^{\mathcal{D}} \Rightarrow 1]\bigr| \le \sum_{r=1}^R \left(\sqrt{\hat{q}_r p_{\max}^{(r)}} + \frac{1}{2} \hat{q}_r p_{\max}^{(r)}\right).
$$

When every distribution has min-entropy at least $\alpha$ ($p_{\max}^{(r)} \le 2^{-\alpha}$), the dominant term is $O(R \sqrt{q \cdot 2^{-\alpha}})$, matching Grover's quadratic speedup over the classical lazy-sampling bound $O(R q 2^{-\alpha})$.

## Proof sketch

First prove the single-reprogramming case without side information (Theorem 6 of Grilo et al.) by bounding the trace distance between the final quantum states before and after reprogramming one point $x_1$ drawn from $p^{(1)}$ after $q_0$ quantum oracle queries via the average query weight placed on $x_1$. Extend to $R$ adaptive reprogramming calls by a hybrid argument over $r = 1, \dots, R$ (where hybrid $r$ has made $\hat{q}_r$ prior queries to $O$), and finally fold the auxiliary side information $X'$ into the distinguisher's internal state.

## Depends on

- [The quantum random oracle model](quantum-random-oracle-model.md)
- [Random-oracle programming at high-min-entropy points](../identical-until-bad-oracle-handlers/random-oracle-programming-at-min-entropy-points.md)
- [Semi-classical one-way to hiding lemma with punctured oracles](semi-classical-o2h-punctured-oracle.md)

## Proof depends on

- [The quantum random oracle model](quantum-random-oracle-model.md)
- [Hybrid argument](../games-and-advantages/advantage-le-sum.md)
- [Semi-classical one-way to hiding lemma with punctured oracles](semi-classical-o2h-punctured-oracle.md)

## Sources

- A. B. Grilo, K. Hövelmanns, A. Hülsing, and C. Majenz, "Tight Adaptive Reprogramming in the QROM", *ASIACRYPT 2021*, LNCS 13090, Theorem 1 ([DOI 10.1007/978-3-030-92062-3_22](https://doi.org/10.1007/978-3-030-92062-3_22)).
