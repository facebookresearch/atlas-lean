# Moments of relative exposure for Markov dosing protocols

For any finite-memory dosing protocol in the nonadherent bolus model, the first two moments of the stationary relative exposure $Z$ are given explicitly in terms of the stationary distribution $\pi$ and the resolvent $(I - \alpha P^\top)^{-1}$, and admit a closed-form series expression on the consecutive-miss chain.

**Setting.** Work in the [nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md) with $\alpha \in (0, 1)$ and $p \in (0, 1)$.

**Theorem.**

1. *Finite-memory protocols.* Let $m \ge 0$, let $P \in \mathbb{R}^{2^{m+1} \times 2^{m+1}}$ and $\pi$ be the transition matrix and stationary law of the finite-memory history chain on $\{0, 1\}^{m+1}$, and let $f : \{0, 1\}^{m+1} \to [0, \infty)$ be any dosing protocol. Define $v \in \mathbb{R}^{2^{m+1}}$ by $v(x) = f(x)\pi(x)$. Then $I - \alpha P^\top$ is invertible, and with $u = (I - \alpha P^\top)^{-1} v$, the first two moments of $Z$ are

    $$
    \mathbb{E}[Z] = \sum_{x \in \{0, 1\}^{m+1}} f(x)\pi(x),
    $$

    $$
    \mathbb{E}[Z^2] = \frac{1 - \alpha}{1 + \alpha}\left(\sum_{x \in \{0, 1\}^{m+1}} 2 f(x) u(x) - \sum_{x \in \{0, 1\}^{m+1}} f(x)^2 \pi(x)\right).
    $$

2. *Consecutive-miss protocols.* On the consecutive-miss history chain on $\mathbb{Z}$ with stationary law $\pi(k) = p^2(1 - p)^k$ ($k \ge 0$) and $\pi(-k) = p(1 - p)^k$ ($k \ge 1$), let $f : \mathbb{Z} \to [0, \infty)$ be linearly bounded with $f(-k) = 0$ for all $k \ge 1$. Then

    $$
    \mathbb{E}[Z] = \sum_{k=0}^\infty f(k)\pi(k),
    $$

    $$
    \mathbb{E}[Z^2] = \frac{1 - \alpha}{1 + \alpha}\left[\frac{2\alpha p\big(1 - \alpha(1 - p)\big)}{1 - \alpha}\,\mathbb{E}[Z]\sum_{k=0}^\infty \alpha^k (1 - p)^k f(k) + \sum_{k=0}^\infty f(k)^2 \pi(k)\right].
    $$

## Depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Remarks

Equation (63) in arXiv:2102.05442 omits the outer factor $(1 - \alpha)/(1 + \alpha)$ when substituting the closed-form solution $u(k)$ into the second-moment identity Eq. (49). Part 2 retains that factor from Eq. (49), which yields the source's Eq. (68) when evaluated on the all-dose protocol $f(k) = k + 1$.

## Proof sketch

Stationarity of $\{X_n\}_{n \in \mathbb{Z}}$ gives the distributional fixed-point identity $A =_{\mathrm{d}} A_1 = \alpha A + f(X_1)$. Taking expectations yields $\mathbb{E}[A] = \mathbb{E}[f(X_1)]/(1 - \alpha)$ and hence $\mathbb{E}[Z] = (1 - \alpha)\mathbb{E}[A] = \mathbb{E}[f(X_0)]$. Squaring $A_1 = \alpha A + f(X_1)$ gives

$$
\mathbb{E}[A^2] = \frac{1}{1 - \alpha^2}\Big(2\alpha\,\mathbb{E}[A f(X_1)] + \mathbb{E}[f(X_1)^2]\Big).
$$

Setting $u(x) = \mathbb{E}[A\,\mathbf{1}_{X_0 = x}]$, stationarity of $(A, X_0) =_{\mathrm{d}} (A_1, X_1)$ and the Markov property yield $u(x) = \alpha \sum_y u(y) P(y, x) + f(x)\pi(x)$, i.e. $(I - \alpha P^\top) u = v$, where $I - \alpha P^\top$ is invertible since $\alpha \in (0, 1)$ and $P$ is row-stochastic. Since

$$
\alpha\,\mathbb{E}[A f(X_1)] = \sum_x f(x)\big(u(x) - f(x)\pi(x)\big),
$$

multiplying by $(1 - \alpha)^2$ gives part 1. On the consecutive-miss chain with $f(-k) = 0$ for $k \ge 1$, the linear system solves in closed form to

$$
u(-1) = \frac{\alpha(1 - p)\big(1 - \alpha(1 - p)\big)}{1 - \alpha}\sum_{k=0}^\infty f(k)\pi(k), \qquad u(k) = \alpha^k p(1 - p)^{k-1} u(-1) + f(k)\pi(k)
$$

for $k \ge 0$, and substituting into part 1 yields part 2.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "What should patients do if they miss a dose of medication? A theoretical approach", *Journal of Pharmacokinetics and Pharmacodynamics* 48 (2021), 873–892, <https://doi.org/10.1007/s10928-021-09777-6>; theorem and equation locators verified in the authors' manuscript arXiv:2102.05442 (2021), Appendix Section A.1 (Theorem 2, Eqs. (48)–(58)) and Section A.2 (Eqs. (59)–(63)), <https://doi.org/10.48550/arXiv.2102.05442>.
