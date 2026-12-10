# Moments of relative exposure for Markov dosing protocols

For any finite-memory dosing protocol in the nonadherent bolus model, the first two moments of the stationary relative exposure $Z$ are given explicitly in terms of the stationary distribution $\pi$ and the resolvent $(I - \alpha P^\top)^{-1}$, and the same resolvent system solves in closed form on the consecutive-miss chain.

**Setting.** Work in the [nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md) with $\alpha \in (0, 1)$ and $p \in (0, 1)$.

**Theorem.**

1. *Finite-memory protocols.* Let $m \ge 0$, let $P \in \mathbb{R}^{2^{m+1} \times 2^{m+1}}$ and $\pi$ be the transition matrix and stationary law of the finite-memory history chain on $\{0, 1\}^{m+1}$, and let $f : \{0, 1\}^{m+1} \to [0, \infty)$ be any dosing protocol. Define $v \in \mathbb{R}^{2^{m+1}}$ by $v(x) = f(x)\pi(x)$. Then $I - \alpha P^\top$ is invertible, and with $u = (I - \alpha P^\top)^{-1} v$, the first two moments of $Z$ are

    $$
    \mathbb{E}[Z] = \sum_{x \in \{0, 1\}^{m+1}} f(x)\pi(x),
    $$

    $$
    \mathbb{E}[Z^2] = \frac{1 - \alpha}{1 + \alpha}\left(\sum_{x \in \{0, 1\}^{m+1}} 2 f(x) u(x) - \sum_{x \in \{0, 1\}^{m+1}} f(x)^2 \pi(x)\right).
    $$

2. *Consecutive-miss protocols.* On the consecutive-miss history chain on $\mathbb{Z}$ with transition matrix $P$ and stationary law $\pi(k) = p^2(1 - p)^k$ ($k \ge 0$) and $\pi(-k) = p(1 - p)^k$ ($k \ge 1$), let $f : \mathbb{Z} \to [0, \infty)$ be linearly bounded with $f(-k) = 0$ for all $k \ge 1$. Then the moment identities of part 1 hold over $x \in \mathbb{Z}$, and the resolvent vector $u(x) = \mathbb{E}[A\,\mathbf{1}_{X_0 = x}]$ solving $u(x) = \alpha \sum_{y \in \mathbb{Z}} u(y) P(y, x) + f(x)\pi(x)$ is given in closed form by

    $$
    u(-1) = \frac{\alpha(1 - p)\big(1 - \alpha(1 - p)\big)}{1 - \alpha}\sum_{k=0}^\infty f(k)\pi(k),
    $$

    $$
    u(-k) = \alpha^{k-1}(1 - p)^{k-1} u(-1) \quad (k \ge 1),
    $$

    $$
    u(k) = \alpha^k p(1 - p)^{k-1} u(-1) + f(k)\pi(k) \quad (k \ge 0).
    $$

## Depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof sketch

Stationarity of $\{X_n\}_{n \in \mathbb{Z}}$ gives the distributional fixed-point identity $A =_{\mathrm{d}} A_1 = \alpha A + f(X_1)$. Taking expectations yields $\mathbb{E}[A] = \mathbb{E}[f(X_1)]/(1 - \alpha)$ and hence $\mathbb{E}[Z] = (1 - \alpha)\mathbb{E}[A] = \mathbb{E}[f(X_0)]$. Squaring $A_1 = \alpha A + f(X_1)$ gives

$$
\mathbb{E}[A^2] = \frac{1}{1 - \alpha^2}\Big(2\alpha\,\mathbb{E}[A f(X_1)] + \mathbb{E}[f(X_1)^2]\Big).
$$

Setting $u(x) = \mathbb{E}[A\,\mathbf{1}_{X_0 = x}]$, stationarity of $(A, X_0) =_{\mathrm{d}} (A_1, X_1)$ and the Markov property yield $u(x) = \alpha \sum_y u(y) P(y, x) + f(x)\pi(x)$, i.e. $(I - \alpha P^\top) u = v$, where $I - \alpha P^\top$ is invertible since $\alpha \in (0, 1)$ and $P$ is row-stochastic. Since

$$
\alpha\,\mathbb{E}[A f(X_1)] = \sum_x f(x)\big(u(x) - f(x)\pi(x)\big),
$$

multiplying by $(1 - \alpha)^2$ gives part 1. On the consecutive-miss chain with $f(-k) = 0$ for $k \ge 1$, the recurrences $u(-k) = \alpha(1 - p) u(-(k - 1))$ ($k \ge 2$), $u(k) = \alpha p u(-k) + f(k)\pi(k)$ ($k \ge 1$), $u(0) = \alpha p \sum_{j \ge 0} u(j) + f(0)\pi(0)$, and $u(-1) = \alpha(1 - p) \sum_{j \ge 0} u(j)$ solve directly for $u(-1)$, $u(-k)$, and $u(k)$, yielding part 2.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "What should patients do if they miss a dose of medication? A theoretical approach", *Journal of Pharmacokinetics and Pharmacodynamics* 48 (2021), 873–892, <https://doi.org/10.1007/s10928-021-09777-6>; theorem and equation locators verified in the authors' manuscript arXiv:2102.05442 (2021), Appendix Section A.1 (Theorem 2, Eqs. (48)–(58)) and Section A.2 (Eqs. (59)–(62) and the closed-form solution for $u$ preceding Eq. (63)), <https://doi.org/10.48550/arXiv.2102.05442>.
