# Consistency of the Extremal Ancestral Search (EASE) algorithm

Under a heavy-tailed linear SCM satisfying von Mises' tail condition with intermediate threshold sequence $k_n \to \infty$, $k_n / n \to 0$, the rank estimator $\hat{\Gamma}^{(n, k_n)}$ is consistent and the Extremal Ancestral Search (EASE) algorithm recovers a valid causal order with probability tending to $1$.

Let $X = (X_1, \dots, X_p)$ ($p \ge 2$ fixed) follow a heavy-tailed linear SCM on a DAG $G = (V, E)$ satisfying the hypotheses of [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](heavy-tailed-linear-scm-causal-tail-asymmetry.md) with common tail index $\alpha = 1/\gamma > 0$. Assume:

- **(A1) von Mises' condition:** every marginal distribution function $F_j$ ($j \in V$) admits a density $f_j = F_j'$ satisfying

$$
\lim_{x \to \infty} \frac{x\, f_j(x)}{1 - F_j(x)} = \frac{1}{\gamma} = \alpha;
$$

- **(A2) Intermediate exceedance sequence:** $k_n \in \mathbb{N}$ satisfies $k_n \to \infty$ and $k_n / n \to 0$ as $n \to \infty$.

Given $n$ i.i.d. copies of $X$, let $\hat{\Gamma}^{(n, k_n)}$ be the $p \times p$ empirical causal tail coefficient matrix. The **EASE algorithm** iteratively selects a node minimizing $M_i = \max_{j \in U \setminus \{i\}} \hat{\Gamma}^{(n, k_n)}_{j \to i}$ over the remaining vertex set $U$ and removes it from $U$, producing a permutation $\hat{\pi}_n$. Then:

1. **Estimator consistency (Theorem 2):** $\hat{\Gamma}^{(n, k_n)}_{j \to k} \xrightarrow{\mathbb{P}} \Gamma_{j \to k}$ as $n \to \infty$ for every distinct $j, k \in V$.
2. **Finite-sample mistake bound (Proposition 2):** writing $\Pi_G$ for the set of valid causal topological orderings of $G$ and $\eta = \max_{u \notin \mathrm{An}(v, G)} \Gamma_{u \to v} < 1$,

$$
\mathbb{P}(\hat{\pi}_n \notin \Pi_G) \le p^2 \max_{i, j \in V :\, i \ne j} \mathbb{P}\!\left(\bigl|\hat{\Gamma}^{(n, k_n)}_{i \to j} - \Gamma_{i \to j}\bigr| > \frac{1 - \eta}{2}\right).
$$

3. **EASE consistency (Corollary 1):** combining (1) and (2) yields $\lim_{n \to \infty} \mathbb{P}(\hat{\pi}_n \in \Pi_G) = 1$.

## Depends on

- [Causal tail coefficient and its rank-based estimator](causal-tail-coefficient.md)
- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](heavy-tailed-linear-scm-causal-tail-asymmetry.md)

## Proof depends on

- [Causal tail coefficient and its rank-based estimator](causal-tail-coefficient.md)
- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](heavy-tailed-linear-scm-causal-tail-asymmetry.md)

## Expansion

Break down into three self-contained statistical components following Gnecco, Meinshausen, Peters, and Engelke (2021), Sections 2.3 and 3 and Appendices B.3–B.5:

1. **Population soundness of EASE (Proposition 1):** prove that when given the exact population matrix $\Gamma$, the greedy minimizer of $M_i = \max_{j \in U \setminus \{i\}} \Gamma_{j \to i}$ is always a source vertex of the induced sub-DAG on $U$.
2. **Consistency of $\hat{\Gamma}^{(n, k_n)}_{j \to k}$ (Theorem 2):** apply tail empirical process convergence under von Mises' condition (A1) and $k_n \to \infty, k_n / n \to 0$ (A2) to control the replacement of $F_k$ by $\hat{F}_k$ over the top $k_n$ exceedances of $X_j$.
3. **Stability bound for EASE (Proposition 2 and Corollary 1):** prove that $\max_{i \ne j} |\hat{\Gamma}^{(n, k_n)}_{i \to j} - \Gamma_{i \to j}| < (1 - \eta)/2$ strictly prevents ties between source and non-source nodes and guarantees $\hat{\pi}_n \in \Pi_G$, and apply a union bound over the $p(p - 1) \le p^2$ ordered pairs.

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Annals of Statistics 49 (2021), 1755–1778, [DOI:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), Section 2.3 (Theorem 2, Eq. 9) and Section 3 (Propositions 1–2, Corollary 1).
