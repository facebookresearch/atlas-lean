# Logistic boosting step with additive and genotype-specific variant scores

**Setting.** Individuals $i = 1,\dots,N$ have inputs $x_i$, disease status $y_i \in \{+1,-1\}$ and current log-odds $\theta_i = F(x_i)$; each variant $v$ of a set of candidates has genotypes $G_v(x) \in \{0,1,2\}$ (minor-allele count). Write $y^\ast_i = (1 + y_i)/2$, $\sigma$ for the logistic function,

$$w_i = \sigma(\theta_i)\bigl(1 - \sigma(\theta_i)\bigr), \qquad z_i = \begin{cases} 1/\sigma(\theta_i) & y_i = +1 \\ -1/\bigl(1 - \sigma(\theta_i)\bigr) & y_i = -1\end{cases}$$

for the [working weights](../working-weight.md) and [working responses](../working-response.md), and, for a variant $v$ and $k = 0,1,2$, $W_v(k) = \sum_{i:G_v(x_i) = k} w_i$ and $U_v(k) = \sum_{i:G_v(x_i) = k} w_i z_i$ for the [class weights](../class-weight.md) and [class responses](../class-response.md). Let $L(f) = \sum_i w_i\bigl(f(x_i) - z_i\bigr)^2$, let

$$f_v(x) = c_v + \alpha_v\,G_v(x), \qquad g_v(x) = \frac{U_v(G_v(x))}{W_v(G_v(x))},$$

with the [intercept](../additive-intercept.md) $c_v$ and the [slope](../additive-slope.md) $\alpha_v$,

$$c_v = \frac{(W_1 + 4W_2)U_0 + 2W_2U_1 - W_1U_2}{W_0W_1 + W_1W_2 + 4W_0W_2}, \qquad \alpha_v = \frac{-(W_1 + 2W_2)U_0 + (W_0 - W_2)U_1 + (2W_0 + W_1)U_2}{W_0W_1 + W_1W_2 + 4W_0W_2},$$

writing $W_k$ and $U_k$ for $W_v(k)$ and $U_v(k)$.

**Theorem.**

1. For each $i$, the [negative log-likelihood](../../../../ComputerScience/machine-learning/supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md) of logistic regression, as a function of the log-odds, has along coordinate $i$ the derivative $\sigma(s) - y^\ast_i$ at every $s$; that derivative has derivative $w_i$ at $\theta_i$; and $z_i = \bigl(y^\ast_i - \sigma(\theta_i)\bigr)/w_i$.
2. If two individuals have different genotypes at $v$, then $L(f_v) \le L\bigl(x \mapsto c + \alpha G_v(x)\bigr)$ for all real $c$ and $\alpha$, with equality only for $c = c_v$ and $\alpha = \alpha_v$.
3. $L(g_v) \le L\bigl(x \mapsto s(G_v(x))\bigr)$ for every $s : \{0,1,2\} \to \mathbb R$, and if every genotype occurs at $v$, equality holds only for $s(k) = U_v(k)/W_v(k)$ for every $k$.
4. If every variant has two individuals with different genotypes and $v$ minimizes $v' \mapsto L(f_{v'})$, then $L(f_v) \le L\bigl(x \mapsto c + \alpha G_{v'}(x)\bigr)$ for every variant $v'$ and all $c$, $\alpha$; and if $v$ minimizes $v' \mapsto L(g_{v'})$, then $L(g_v) \le L\bigl(x \mapsto s(G_{v'}(x))\bigr)$ for every $v'$ and $s$.

## Remarks

The source's claims beyond the statement above. Ohta, Tanigawa, Suzuki, Kellis and Morishita call the scores $U_v(k)/W_v(k)$ "the provably optimal genotype-dependent scores" (Results, "Overview of the GenoBoost study"), and refer to their Supplementary Methods, Theorems 1–7, for the proofs of optimality.

## Sources

- R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis, S. Morishita, "A polygenic score method boosted by non-additive models", Nature Communications 15 (2024) 4433, Methods (overview of the GenoBoost algorithm), Algorithm 1, Eqs (1)–(7), <https://doi.org/10.1038/s41467-024-48654-x>, PMCID PMC11522481. Item 1, the conditions and the uniqueness in items 2 and 3, and item 4 are derived here.
