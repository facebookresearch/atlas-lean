# Mutual information test score for high-order dynamic Bayesian networks

Let $X_1, \dots, X_n$ be discretized gene expression variables observed as $m$ time series of lengths $N_1, \dots, N_m$, with $r_i$ states for $X_i$. A **$d$-th order dynamic Bayesian network** (DBN) with only inter-time-slice edges assigns to each $X_i[t]$ a parent set

$$Pa_i = \{ X_{i_1}[t - \delta_{i1}], \dots, X_{i_{s_i}}[t - \delta_{i s_i}] \}, \qquad 1 \le \delta_{ij} \le d,$$

a subset of $X^d = X[t-1] \cup \dots \cup X[t-d]$. Let $I_s(X_i, Pa_i)$ be the empirical **time-delayed mutual information**, computed after shifting the target forward by $d$ steps and each parent forward by $d - \delta_{ij}$ steps, so that only aligned samples within a single series are used; the number of effective observations is

$$N_e = \sum_{l=1}^{m} N_l - m d.$$

Here $d \ge 1$, every series has length $N_l \ge d$, at least one aligned sample exists, and $I_s$ is the mutual information, in nats, of the empirical joint law of $X_i$ and $Pa_i$ that gives each aligned sample equal weight.

The **MIT score** of the DBN $G$ on data $D$ is

$$S_{MIT}(G : D) = \sum_{i \,:\, Pa_i \ne \emptyset} \left( 2 N_e\, I_s(X_i, Pa_i) - \sum_{j=1}^{s_i} \chi_{\alpha,\, l_{i\sigma_i(j)}} \right),$$

where $0 < \alpha < 1$. For $l>0$, $\chi_{\alpha,l}$ is the $\alpha$-quantile of the $\chi^2(l)$ distribution. For $l=0$, use `cdfQuantile (chiSquareMeasure 0) α` by convention; the underlying measure is zero, not a probability law. The parents are ordered by a permutation $\sigma_i$ with non-increasing numbers of states, and

$$l_{i\sigma_i(1)} = (r_i - 1)(r_{i\sigma_i(1)} - 1), \qquad l_{i\sigma_i(j)} = (r_i - 1)(r_{i\sigma_i(j)} - 1) \prod_{k=1}^{j-1} r_{i\sigma_i(k)} \quad (j \ge 2)$$

(Eqs. (1)-(3) of the source). If all variables have $k$ states, the penalty of a parent set depends only on its size $s$: $u(s) = \sum_{j=1}^{s} \chi_{\alpha, (k-1)^2 k^{j-1}}$ (Proposition 3 of the source).

## Background

- [Chi-square distribution](../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Sources

- N. X. Vinh, M. Chetty, R. Coppel and P. P. Wangikar, *Gene regulatory network modeling via global optimization of high-order dynamic Bayesian network*, BMC Bioinformatics 13 (2012), 131. DOI: <https://doi.org/10.1186/1471-2105-13-131>. PMCID: PMC3433362.
