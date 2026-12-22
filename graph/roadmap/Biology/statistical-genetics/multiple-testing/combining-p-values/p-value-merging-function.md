# p-value merging functions

Let $K \in \mathbb{N}$. A function $F : [0, 1]^K \to \mathbb{R}$, with the coordinatewise order and the Borel $\sigma$-algebra, is a **merging function** if

- $F$ is increasing: $F(p) \le F(q)$ whenever $p_k \le q_k$ for every $k$;
- $F$ is measurable;
- $F(p) \ge 0$ for every $p$, so that $F$ maps $[0, 1]^K$ to $[0, \infty)$;
- for every probability space $(\Omega, \mathbb{P})$ and all random variables $U_1, \dots, U_K : \Omega \to [0, 1]$, each uniformly distributed on $[0, 1]$ and with arbitrary dependence, $F(U_1, \dots, U_K)$ is a [p-variable](../../../../Probability/hypothesis-testing/multiple-testing/valid-p-values-and-false-discovery-proportion/is-valid-pvalue.md): $\mathbb{P}(F(U_1, \dots, U_K) \le t) \le t$ for every $t \in [0, 1]$.

## Remarks

Vovk and Wang (Section 2, Eqs. (4) and (5)) define a p-variable by $\mathbb P(P \le \epsilon) \le \epsilon$ for all $\epsilon \in (0, 1)$ and a merging function as an increasing Borel function $F : [0, 1]^K \to [0, \infty)$ with $\sup\{\mathbb P(F(U_1, \dots, U_K) \le \epsilon) : U_1, \dots, U_K \text{ uniform}\} \le \epsilon$ for each $\epsilon \in (0, 1)$; the endpoints $t = 0$ and $t = 1$ add nothing, the first by letting $\epsilon$ decrease to $0$. Which probability spaces carry the uniform variables does not matter: the condition depends only on the joint law of $(U_1, \dots, U_K)$, which can be realized on $[0, 1]^K$ itself.

$F$ is [precise](is-precise-merging-function.md) if equality holds in (5) for every $\epsilon$ (Eq. (6)). A family $(F_K)_{K \ge 2}$ of merging functions is [asymptotically precise](is-asymptotically-precise-family.md) if for every $a \in (0, 1)$, $a F_K$ fails to be a merging function for all large enough $K$. If $F$ is a merging function and $P_1, \dots, P_K$ are p-variables with values in $[0, 1]$ on one probability space, then $F(P_1, \dots, P_K)$ is a p-variable ([merging p-variables](is-valid-pvalue-comp.md)). The classical example is the Bonferroni function $K \min(p_1, \dots, p_K)$.

## Expansion

For the last claim, each p-variable $P_k$ dominates a uniform variable $U_k = \mathbb P(P_k < P_k(\omega)) + \Theta(\omega)\, \mathbb P(P_k = P_k(\omega))$ built with an independent uniform $\Theta$; since $F$ is increasing, $F(P) \ge F(U)$ pointwise, so $\mathbb P(F(P) \le \epsilon) \le \mathbb P(F(U) \le \epsilon) \le \epsilon$ (Section 2). Lemma 1 of the source restates (5) as a lower bound on the smallest left $\epsilon$-quantile of $F(U_1, \dots, U_K)$ over all dependence structures, which connects merging functions to robust risk aggregation.

## Sources

- V. Vovk and R. Wang, Combining p-values via averaging, Biometrika 107 (2020). <https://doi.org/10.1093/biomet/asaa027>; numbering follows the preprint <https://arxiv.org/abs/1212.4966> (version 5).
