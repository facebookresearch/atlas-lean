# Matzkin–Richter strictly concave rationalization

Matzkin and Richter proved that the strong axiom of revealed preference is exactly the condition under which finite demand data come from a continuous, strictly concave and strictly monotone utility with unique optima.

**Setting.** Let data $(p^t, x^t)_{t=1}^T$ consist of prices $p^t \in \mathbb{R}^L_{++}$ and bundles $x^t \in \mathbb{R}^L_+$. Write $x^t R^0 x$ if $p^t \cdot x \le p^t \cdot x^t$, and let $R$ be the transitive closure of $R^0$ on the observed bundles. The data satisfy SARP if $x^t R x^s$ and $x^t \ne x^s$ imply $p^s \cdot x^t > p^s \cdot x^s$.

**Theorem (Matzkin and Richter 1991).** There is a continuous, strictly concave and strictly increasing $u \colon \mathbb{R}^L_+ \to \mathbb{R}$ such that, for every $t$, $x^t$ is the unique maximizer of $u$ on $\{x \in \mathbb{R}^L_+ : p^t \cdot x \le p^t \cdot x^t\}$, if and only if the data satisfy SARP.

**Remarks.** Strictly increasing means $x \ge y$ and $x \ne y$ imply $u(x) > u(y)$. Necessity holds because unique maximization makes every revealed comparison between distinct bundles strict.

## Depends on

None.

## Proof depends on

None.

## Expansion

- From SARP derive strict Afriat-type inequalities $U^s < U^t + \lambda^t p^t \cdot (x^s - x^t)$ for $x^s \ne x^t$, with $\lambda^t > 0$.
- The concave function $\min_t \{U^t + \lambda^t p^t \cdot (x - x^t)\}$ rationalizes the data but is only weakly concave.
- Add a small strictly concave, strictly increasing perturbation whose gradients preserve the strict inequalities, which yields strict concavity and unique optima.

## Sources

- [Matzkin, R. L. and Richter, M. K. (1991). Testing strictly concave rationality. Journal of Economic Theory 53, 287-303.](https://doi.org/10.1016/0022-0531(91)90157-y)
