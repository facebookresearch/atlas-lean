# Comparative risk aversion through Arrow–Pratt coefficients

For agents $i$ and $j$ with utility functions $u_i, u_j : \mathbb R \to \mathbb R$ that are strictly increasing, strictly concave and twice continuously differentiable, where a gamble is a real random variable with finitely many values, each with positive probability, some negative and with positive expectation, and an agent with utility $u$ accepts a gamble $g$ at wealth $w$ if $\mathbb E\, u(w + g) > u(w)$ and rejects it otherwise, let $\rho_i(w) = -u_i''(w)/u_i'(w)$ be the [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md) of $i$ at wealth $w$. Call $i$ *no less risk averse* than $j$ if at every wealth $j$ accepts every gamble that $i$ accepts, and *uniformly no less risk averse* than $j$ if whenever $i$ accepts a gamble at some wealth, $j$ accepts it at every wealth. Then:

1. $i$ is no less risk averse than $j$ if and only if $\rho_i(w) \ge \rho_j(w)$ for all $w$;
2. $i$ is uniformly no less risk averse than $j$ if and only if $\rho_i(w_i) \ge \rho_j(w_j)$ for all $w_i$ and $w_j$.

## Background

- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.A, statements (4.1.1) and (4.1.2) (compared against the page image); proofs in Section X.A–C (Lemma 2, Corollary 3, Lemma 4, proofs of (4.1.1) and (4.1.2)). The source adds "(i.e., $\min_w \rho_i(w) \ge \max_w \rho_j(w)$)" to (4.1.2); the page states the inequality for all pairs of wealth levels, which is the source's condition.
