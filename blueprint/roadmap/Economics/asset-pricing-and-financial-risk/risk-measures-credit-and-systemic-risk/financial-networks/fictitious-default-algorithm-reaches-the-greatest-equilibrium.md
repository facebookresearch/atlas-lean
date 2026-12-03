# Fictitious default algorithm reaches the greatest equilibrium

Consider the [generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md) for a model as in [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with $\sum_j C_{ij} < 1$ and $\lambda_i > 0$ for every bank $i$. Let $(p^+, q^+)$ be the greatest price-payment equilibrium of [clearing with bankruptcy costs, fire sales and cross-holdings](clearing-with-bankruptcy-costs-fire-sales-and-cross-holdings.md).

**Theorem.**

1. In every update step, the system for the current default set has a greatest solution below the current pair, so the algorithm is well defined.
2. The pairs it produces are non-increasing, $(p^{(k+1)}, q^{(k+1)}) \le (p^{(k)}, q^{(k)})$, and dominate the greatest equilibrium, $(p^{(k)}, q^{(k)}) \ge (p^+, q^+)$.
3. The default sets are non-decreasing, $D_k \subseteq D_{k+1}$, and the algorithm stops after at most $n + 1$ updates, with output $(p^+, q^+)$.

*Proof outline (from the source).*

- *Part 1 and the first half of part 2.* For the default set $D_k$, start the recursion that maps $(x, y)$ to the right-hand sides of the system for $D_k$ at $(p^{(k)}|_{D_k}, q^{(k)})$. By induction on the recursion index, its iterates are non-increasing. The first step uses $\alpha, \beta \le 1$, the default inequality $w^*_i(p^{(k)}, q^{(k)}) < 0$ for $i \in D_k \setminus D_{k-1}$, and $\lambda_i \le \mu_i \le 1$. Later steps use part 2 of the essential net worths theorem and that $f$ is decreasing. By the recursion theorem, the limit of the iterates is the greatest solution below the starting pair, giving $(p^{(k+1)}, q^{(k+1)}) \le (p^{(k)}, q^{(k)})$ and hence $D_k \subseteq D_{k+1}$.
- *Second half of part 2.* By induction on $k$, starting from $(\bar p, q_0) \ge (p^+, q^+)$: every bank in $D_k$ also defaults at $(p^+, q^+)$, and every iterate of the recursion for $D_k$ dominates $(p^+, q^+)$. This uses part 2 of the essential net worths theorem, $p^+ \le \bar p$, and the equilibrium equations of $(p^+, q^+)$.
- *Part 3.* If $D_{k+1} = D_k$, the current pair is a fixed point of $\Phi$: a bank $i$ with $w^*_i < 0$ exchanges all its cross-holdings ($\nu_i = 1$, $\mu_i = \lambda_i$) and sells all its illiquid holdings, since otherwise its default inequality $\bar p_i - r_i - \sum_j \Pi_{ji} p_j > s_i q + g_i(X_i)$ would fail (with $g_i$ and $X_i$ as in the proof of the essential net worths theorem), so the system for $D_k$ agrees with $\chi$ and $f \circ \theta$ at the current pair. It dominates $(p^+, q^+)$, so it equals $(p^+, q^+)$. Otherwise the default set gains a bank, which can happen at most $n$ times after the first update.

## Depends on

- [Generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md): the algorithm, the system for a default set and greatest solutions below a pair.
- [Clearing with bankruptcy costs, fire sales and cross-holdings](clearing-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the greatest price-payment equilibrium.

## Proof depends on

- [Essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md): monotonicity of $w^*$ in payments and price.
- [Price-payment map is a monotone self-map](price-payment-map-is-a-monotone-self-map.md): $\Phi$ maps $[0, \bar p] \times [q_{\min}, q_0]$ into itself, so $(\bar p, q_0) \ge (p^+, q^+)$.
- [Recursion for a default set converges to the greatest solution below its start](recursion-for-a-default-set-converges-to-the-greatest-solution-below-its-start.md): the recursion for each default set is non-increasing and converges to a solution of the system for $D_k$, which dominates every solution below its starting pair.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Theorem 3.5 and its proof in the section “Proofs”, steps (i)–(iii) (for $\lambda \in [0, 1]^n$; this page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$). The proof's reference to “Definition 3.1” is to the price-payment equilibrium of Definition 2.3.
