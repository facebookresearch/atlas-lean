# Learning models with uniform performance via f-divergence DRO

For Cressie–Read f-divergence balls, the empirical robust risk concentrates at rate n^{-1/(k_* or 2)}, this rate is minimax optimal, and the robust risk bounds the risk of every subpopulation of mass at least an explicit threshold.

**Theorem (uniform performance via f-divergence DRO).** For $k \in (1, \infty)$ let $f_k(t) = \frac{t^k - k t + k - 1}{k(k-1)}$, $k_* = k/(k-1)$, $c_k(\rho) = (1 + k(k-1)\rho)^{1/k}$ and $p_k = (1 + k(k-1)\rho)^{-1/(k-1)}$ for a radius $\rho > 0$, and define the robust risk

$$
\mathcal{R}_k(\theta; P) = \sup_{Q \ll P} \bigl\{ \mathbb{E}_Q[\ell(\theta; X)] : D_{f_k}(Q \,\|\, P) \le \rho \bigr\}.
$$

Assume $\ell(\theta; x) \in [0, M]$ for all $\theta \in \Theta$ and $x$.

1. (Concentration for a fixed parameter.) There is a constant $C_k(\rho)$ depending only on $k$ and $\rho$ such that for fixed $\theta$ and $t > 0$, whenever $n \ge k \vee 3$, with probability at least $1 - 2e^{-t}$,

$$
\bigl| \mathcal{R}_k(\theta; \widehat P_n) - \mathcal{R}_k(\theta; P_0) \bigr| \le C_k(\rho) \, M \, n^{-\frac{1}{k_* \vee 2}} \bigl( 1 + \sqrt{t + 2 \log n} \bigr) .
$$

A covering argument over $\{\ell(\theta; \cdot) : \theta \in \Theta\}$ in the sup norm gives the same bound uniformly in $\theta$, with $t$ replaced by $t$ plus the logarithm of a covering number.
2. (Subpopulations.) For an event $A$ with $P(A) > 0$, the conditional law $P(\cdot \mid A)$ satisfies $D_{f_k}(P(\cdot \mid A) \| P) = \bigl( P(A)^{1-k} - 1 \bigr) / (k(k-1))$, which is at most $\rho$ exactly when $P(A) \ge p_k$. Hence $\mathbb{E}_P[\ell(\theta; X) \mid A] \le \mathcal{R}_k(\theta; P)$ for every event with $P(A) \ge p_k$, and minimizing the robust risk controls the worst-case risk over all subpopulations of mass at least $p_k$.
3. (Optimality of the rate.) For estimating the robust risk $\mathcal{R}_k(Z)$ of a random loss $Z$ with values in $[0, M]$ from $n$ i.i.d. samples, the minimax error over all such distributions is at least $c'_k(\rho) \, M \, n^{-1/(k_* \vee 2)}$ for all $n$ large enough, with $c'_k(\rho) > 0$ depending only on $k$ and $\rho$; the source's Theorem 3 gives an explicit expression, the maximum of an $n^{-1/2}$ term and an $n^{-1/k_*}$ term, so the rate in item 1 cannot be improved in general.

## Expansion

Item 1 rewrites the robust risk through its dual, $\mathcal{R}_k(\theta; P) = \inf_\eta \{ c_k(\rho) \mathbb{E}_P[(\ell - \eta)_+^{k_*}]^{1/k_*} + \eta \}$, and controls the empirical $L^{k_*}$ norm of the positive part, whose concentration is of order $n^{-1/k_*}$ for $k_* > 2$ and $n^{-1/2}$ otherwise. Item 2 is the explicit divergence computation for a conditional law, whose likelihood ratio is $\mathbf{1}_A / P(A)$. Item 3 uses two-point lower bounds with distributions that put mass near the subpopulation threshold $p_k$. Pages needed: the Cressie–Read family and its dual representation, concentration of empirical $L^q$ norms of bounded variables, the covering argument, the subpopulation divergence formula, and the two-point lower bounds.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. C. Duchi and H. Namkoong, *Learning models with uniform performance via distributionally robust optimization*, Annals of Statistics 49(3), 1378-1406, 2021, Theorems 2 and 3, with numbering as in arXiv:1810.08750v6. <https://doi.org/10.1214/20-AOS2004>
