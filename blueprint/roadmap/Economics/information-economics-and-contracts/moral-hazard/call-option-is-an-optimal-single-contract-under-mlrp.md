# Under the monotone likelihood ratio property a call option is an optimal single contract

In the setting of [an optimal single contract pays only at an extreme likelihood ratio](optimal-single-contract-pays-at-an-extreme-likelihood-ratio.md) (multiplicative separability, a type distribution $\mu$, probabilities at least $\underline p > 0$), a contract $w$ satisfies *free disposal* if the principal's net output is nondecreasing in output:

$$
w_i - w_{i-1} \ \le\ x_i - x_{i-1} \quad \text{for } i = 2, \dots, N .
$$

For a real $s \le x_N$, the *call option* with strike $s$ is the contract $w^{(s)}_i = \max(x_i - s, 0)$; it satisfies limited liability and free disposal, and it leaves the principal the *debt* payment $x_i - w^{(s)}_i = \min(x_i, s)$.

Let $w \ge 0$ be a contract satisfying free disposal, and let $e : \Theta \to E$ assign to each type an effort $e(\theta)$ maximizing $v^\theta_{\cdot}(w)$, with $\theta \mapsto p^\theta_{e(\theta),i}$ measurable for each $i$. Write $\bar p_i = \int_\Theta p^\theta_{e(\theta),i}\, d\mu(\theta)$, $h_i = h(x_i)$ and $H(w) = \sum_i h_i w_i$. Assume the *monotone likelihood ratio property for these efforts*: for every $\theta$, $h_i / p^\theta_{e(\theta),i}$ is nondecreasing in $i$.

**Theorem.** If $H(w) \ge 0$, there is a strike $s \le x_N$ with $H(w^{(s)}) = H(w)$ and $\sum_i \bar p_i\, w^{(s)}_i \le \sum_i \bar p_i\, w_i$. Each $e(\theta)$ is then optimal for type $\theta$ under $w^{(s)}$, so offering $w^{(s)}$ to all types with the same efforts is a mechanism satisfying free disposal whose expected profit is at least that of offering $w$. In particular, if $w$ is an optimal single contract among those satisfying free disposal and $H(w) \ge 0$, a single debt contract is optimal too.

*Why.* By multiplicative separability, effort incentives under a contract depend on it only through $H$, so the efforts stay optimal under any contract with the same $H$, and expected profit is $\sum_i \bar p_i x_i - \sum_i \bar p_i w_i$. Let $r_i = h_i / \bar p_i$. Monotonicity carries over to the average: $h_i\, p^\theta_{e(\theta),i+1} \le h_{i+1}\, p^\theta_{e(\theta),i}$ for every $\theta$, and integrating gives $h_i \bar p_{i+1} \le h_{i+1} \bar p_i$, so $r$ is nondecreasing.

If $H(w) = 0$, take $s = x_N$, the zero contract. Otherwise $w \ne 0$, so $C(w) = \sum_i \bar p_i w_i > 0$. The cost $C(s) = \sum_i \bar p_i \max(x_i - s, 0)$ of the option is continuous and nonincreasing in $s$, equals $0$ at $s = x_N$ and tends to $\infty$ as $s \to -\infty$, so some $s_0$ has $C(s_0) = C(w)$. Compare $w^{(s_0)}$ with $w$ through $d_i = w^{(s_0)}_i - w_i$. Where $x_i \le s_0$, $d_i = -w_i \le 0$. For consecutive indices with $x_{i-1} \ge s_0$, free disposal of $w$ gives $w^{(s_0)}_i - w^{(s_0)}_{i-1} = x_i - x_{i-1} \ge w_i - w_{i-1}$, so $d_i \ge d_{i-1}$. Hence $d$ crosses zero once: there is $m$ with $d_i \le 0$ for $i < m$ and $d_i \ge 0$ for $i \ge m$. Since $\sum_i \bar p_i d_i = 0$ and $r$ is nondecreasing,

$$
H(w^{(s_0)}) - H(w) = \sum_i \bar p_i\, r_i\, d_i = \sum_i \bar p_i\,(r_i - r_m)\, d_i \ \ge\ 0 ,
$$

each term being a product of two numbers of the same sign (if no such $m \le N$ exists, all $d_i \le 0$ with $\sum_i \bar p_i d_i = 0$, so $d = 0$). Now $s \mapsto H(w^{(s)})$ is continuous on $[s_0, x_N]$, at least $H(w)$ at $s_0$ and $0 \le H(w)$ at $x_N$, so some $s \in [s_0, x_N]$ has $H(w^{(s)}) = H(w)$, and $C(s) \le C(s_0) = C(w)$ because $C$ is nonincreasing.

## Depends on

- [Screening with moral hazard under limited liability](screening-with-moral-hazard-under-limited-liability.md), for the model and multiplicative separability.
- [An optimal single contract pays only at an extreme likelihood ratio](optimal-single-contract-pays-at-an-extreme-likelihood-ratio.md), for the type distribution, the induced probabilities $\bar p_i$ and the bound $\underline p$.

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md), applied to $C$ (on an interval $[s_1, x_N]$ with $C(s_1) \ge C(w)$) and to $s \mapsto H(w^{(s)})$ on $[s_0, x_N]$, each after negating the function so that it increases from the left endpoint to the right.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Section 3 (free disposal (FD), debt contracts, Definition 2 and the equivalent form of MLRP derived in Appendix A), Theorem 2 and its proof in Appendix A. The source's Theorem 2 asserts the existence of an optimal free-disposal mechanism giving a single debt contract; this page states the replacement of a given single contract with nonnegative incentive level $H(w) \ge 0$ by a call option of equal incentive level and no higher expected cost, takes the monotone likelihood ratio property for the efforts in use as its hypothesis, and proves the replacement by a single-crossing comparison instead of the source's first-order conditions. Read in the published version (open access, CC BY-NC 4.0).
