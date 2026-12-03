# Recursion for a default set converges to the greatest solution below its start

Consider the [generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md) for a model as in [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with $\sum_j C_{ij} < 1$ and $\lambda_i > 0$ for every bank $i$. Fix a default set $D \subseteq N$, let $B = \mathbb{R}^D_+ \times [q_{\min}, q_0]$, and let $T_D : B \to \mathbb{R}^D \times \mathbb{R}$ map $(x, y)$ to the right-hand sides of the system for $D$, so that the solutions of the system in $B$ are the fixed points of $T_D$.

**Theorem.**

1. $T_D$ maps $B$ into itself and is non-decreasing: $(x, y) \le (x', y')$ implies $T_D(x, y) \le T_D(x', y')$.
2. Let $D = D_k$ be the default set of an update step of the algorithm, let $z^0 = (p^{(k)}|_{D}, q^{(k)})$ be the current pair restricted to $D$, suppose $T_D(z^0) \le z^0$, and put $z^{\nu + 1} = T_D(z^\nu)$. Then $(z^\nu)$ is non-increasing and converges to a solution $\bar z$ of the system for $D$, and $\bar z \ge z$ for every solution $z \in B$ with $z \le z^0$.

*Proof.*

1. Every term on the right-hand side of the equation for $x_i$ is non-negative. The argument of $f$ in the equation for $y$ lies in $[0, \sum_i s_i]$, since each $\min(\zeta^D_i / y, s_i)$ lies in $[0, s_i]$; as $f$ is decreasing, its value lies in $[f(\sum_i s_i), f(0)] = [q_{\min}, q_0]$. Monotonicity: let $(x, y) \le (x', y')$. Then $p^D(x) \le p^D(x')$, so $w^*(x, y) \le w^*(x', y')$ by part 2 of the essential net worths theorem. The right-hand side for $x_i$ is non-decreasing in $y$, in $x$ and in $w^*$, since $\alpha, \beta, s_i, \Pi, \lambda_i, C \ge 0$. Also $\zeta^D_i(x, y) \ge \zeta^D_i(x', y') \ge 0$, hence $\zeta^D_i(x, y) / y \ge \zeta^D_i(x', y') / y'$, so the argument of $f$ is at least as large at $(x, y)$ as at $(x', y')$, and since $f$ is decreasing the right-hand side for $y$ is at most as large.
2. By induction, $z^{\nu + 1} \le z^\nu$: this holds for $\nu = 0$ by assumption, and $z^{\nu + 1} \le z^\nu$ gives $z^{\nu + 2} = T_D(z^{\nu + 1}) \le T_D(z^\nu) = z^{\nu + 1}$ by part 1. The sequence lies in $B$ by part 1, so it is bounded below by $(0, q_{\min})$ and converges componentwise to some $\bar z \in B$, as $B$ is closed. $T_D$ is continuous (shown below), so $\bar z = \lim T_D(z^\nu) = T_D(\bar z)$. If $z = T_D(z)$ and $z \le z^0$, then by induction and part 1, $z = T_D^\nu(z) \le T_D^\nu(z^0) = z^\nu$ for every $\nu$, so $z \le \bar z$. $\square$

*Continuity of $T_D$.* The map $x \mapsto p^D(x)$ is affine, $\max$, $\min$ and sums are continuous, $y \ge q_{\min} > 0$ makes $\zeta^D_i / y$ continuous, and $f$ is continuous, so it suffices that $w^*$ is continuous. Let $\Psi$ and $\Psi'$ be the maps of the essential net worths theorem for data $(p, q)$ and $(p', q')$, with fixed points $w$ and $w'$, and let $\kappa = \max_j \sum_i C_{ji} < 1$. Since $|\max(a, 0) - \max(b, 0)| \le |a - b|$ and $|\min(a, c) - \min(b, c)| \le |a - b|$, the quantities $d_i$ and $g_i$ of that proof change by at most a constant times $\|p - p'\|_1 + |q - q'|$, uniformly in the net worths, so that

$$
\|\Psi(v) - \Psi'(v)\|_1 \le \frac{\|p - p'\|_1 + (\sum_i s_i) |q - q'|}{\min_i \lambda_i} \quad \text{for every } v .
$$

The contraction estimate gives $\|w - w'\|_1 \le \kappa \|w - w'\|_1 + \|\Psi(w') - \Psi'(w')\|_1$, hence

$$
\|w - w'\|_1 \le \frac{\|p - p'\|_1 + (\sum_i s_i) |q - q'|}{(1 - \kappa) \min_i \lambda_i} .
$$

The theorem does not show that $\bar z$ dominates solutions that are not below $z^0$.

## Depends on

- [Generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md): the system for a default set.
- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the inverse demand function $f$ and $q_{\min}$.

## Proof depends on

- [Essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md): monotonicity of $w^*$ (part 2), and the contraction estimate used for the continuity of $w^*$.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: proof of Theorem 3.5 in the section “Proofs”, step (i), which runs this recursion from $(p^{(k)}|_{D_k}, q^{(k)})$ and shows that it is non-increasing (for $\lambda \in [0, 1]^n$; this page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$); Section 2, where $f$ is positive, continuous and decreasing.
