# Candes-Tao oracle inequality for the Dantzig selector

Under a uniform uncertainty principle, the Dantzig selector estimates a sparse regression vector within a $\log p$ factor of the ideal oracle risk $\sum_i \min(\beta_i^2, \sigma^2)$.

Let $y = X\beta + z$ with $X \in \mathbb{R}^{n \times p}$, $p \ge 2$, columns of unit Euclidean norm and $z \sim N(0, \sigma^2I_n)$. For a tuning level $\lambda_p > 0$ let $\hat\beta$ solve $\min\|\tilde\beta\|_1$ subject to $\|X^{\top}(y - X\tilde\beta)\|_\infty \le \lambda_p\sigma$. Let $\delta_S$ be the restricted isometry constants and $\theta_{S,S'}$ the restricted orthogonality constants of $X$.

**Theorem (Candes-Tao).** (i) Let $\beta$ be $S$-sparse with $\delta_{2S} + \theta_{S,2S} < 1$, let $a \ge 0$ and $\lambda_p = \sqrt{2(1+a)\log p}$. Then with probability exceeding $1 - (\sqrt{\pi\log p}\;p^{a})^{-1}$,

$$
\|\hat\beta - \beta\|_2^{2} \le C_1^{2}\lambda_p^{2}\,S\,\sigma^{2}, \qquad C_1 = \frac{4}{1 - \delta_S - \theta_{S,2S}} .
$$

(ii) Let $t \in (0,1)$, $a \ge 0$, $\lambda_p = (\sqrt{1+a} + t^{-1})\sqrt{2\log p}$, and let $\beta$ be $S$-sparse with $\delta_{2S} + \theta_{S,2S} < 1 - t$. Then with probability exceeding $1 - (\sqrt{\pi\log p}\;p^{a})^{-1}$,

$$
\|\hat\beta - \beta\|_2^{2} \le C_2^{2}\lambda_p^{2}\Big( \sigma^{2} + \sum_{i=1}^{p}\min(\beta_i^{2}, \sigma^{2}) \Big),
$$

with $C_2$ depending only on $\delta_{2S}$ and $\theta_{S,2S}$; this is within a logarithmic factor of the ideal oracle risk.

## Expansion

On the event $\|X^\top z\|_\infty \le \lambda_p\sigma$, whose probability follows from the Gaussian maximal inequality for $p$ unit-variance coordinates, the true $\beta$ is feasible for the Dantzig constraint, so $\|\hat\beta\|_1 \le \|\beta\|_1$ places $h = \hat\beta - \beta$ in the $\ell_1$ descent cone of $\beta$, while both constraints give $\|X^\top Xh\|_\infty \le 2\lambda_p\sigma$. Splitting $h$ into blocks of size $S$ ordered by magnitude and using the restricted isometry and restricted orthogonality constants on the cone converts these into an $\ell_2$ bound on $h$; the oracle form follows by comparing with the ideal subset of coordinates whose magnitude exceeds $\sigma$. A good expansion adds pages for the Gaussian maximal inequality, restricted orthogonality constants and the cone argument for the Dantzig constraint.

## Depends on

- [The restricted isometry property of order $s$ with constant $\delta$](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Proof depends on

- [The restricted isometry property of order $s$ with constant $\delta$](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Sources

- Emmanuel Candes, Terence Tao, *The Dantzig selector: statistical estimation when p is much larger than n*, Annals of Statistics 35(6) (2007), Theorems 1.1 and 1.2 (oracle inequalities for the Dantzig selector). <https://doi.org/10.1214/009053606000001523>
