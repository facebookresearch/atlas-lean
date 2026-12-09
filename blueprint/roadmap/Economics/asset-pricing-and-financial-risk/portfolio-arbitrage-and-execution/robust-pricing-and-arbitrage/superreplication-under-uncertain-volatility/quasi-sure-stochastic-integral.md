# The quasi-sure stochastic integral

In the [quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md) with a set $\mathcal P$ satisfying $H(\mu)$, the map sending an elementary process $h = \sum_{i=0}^N k_{t_i} 1_{]t_i, t_{i+1}]}$ to $I_T(h) = \sum_{i=0}^N k_{t_i}(B_{t_{i+1}} - B_{t_i})$ takes values in $\mathbb L$ and satisfies $c(I_T(h)) \le \|h\|_{\mathcal H}$. It extends uniquely to a continuous linear map $I_T : \mathcal H \to \mathbb L$ with the same bound.

## Depends on

- [Quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md)

## Proof route

For an elementary $h$, each $k_{t_i}(B_{t_{i+1}} - B_{t_i})$ lies in $\mathbb L$: truncations of polynomials in increments of $B$ times bounded continuous functions converge in capacity, by moment bounds for $B$ that are uniform over $\mathcal P$ under $H(\mu)$. For each $P \in \mathcal P$ the Itô isometry and $H(\mu)$ give $\|I_T(h)\|^2_{L^2(P)} \le E_P\int_0^T h_s^2\,d\mu_s$, and taking the supremum over $P$ gives the bound, from which the extension follows by density.

## Sources

- L. Denis and C. Martini, "A theoretical framework for the pricing of contingent claims in the presence of model uncertainty", *The Annals of Applied Probability* 16(2):827–852, 2006, <https://doi.org/10.1214/105051606000000169>, read from the Institute of Mathematical Statistics electronic reprint arXiv:math/0607111v1, which differs from the original only in pagination and typographic detail: Section 2.1.2, Proposition 2.3; Section 2.2.1, Theorem 2.8 and its proof.
