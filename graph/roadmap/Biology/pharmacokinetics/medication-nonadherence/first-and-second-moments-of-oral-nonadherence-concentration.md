# First and second moments of oral nonadherence concentration

For any finite-memory Markov adherence chain and dosing protocol in the one-compartment oral model, the first and second moments of the pullback perpetuities $A$ and $B$ and of the limiting concentration $C(t)$ are determined explicitly by the stationary law $\pi$ and the resolvent matrices $(I - \alpha P^\top)^{-1}$ and $(I - \beta P^\top)^{-1}$.

**Setting.** Work in the [one-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md) with $k_a, k_e > 0$ ($k_a \neq k_e$), $\alpha = e^{-k_e \tau} \in (0, 1)$, $\beta = e^{-k_a \tau} \in (0, 1)$, stationary irreducible Markov history chain $\{X_n\}_{n \in \mathbb{Z}}$ on $\{0, 1\}^{m+1}$ with transition matrix $P$ and stationary distribution $\pi$, and dosing protocol $f : \{0, 1\}^{m+1} \to [0, \infty)$. Define $v \in \mathbb{R}^{2^{m+1}}$ by $v(x) = f(x)\pi(x)$.

**Theorem.**

1. *First moments.* For every $t \in [0, \tau]$,

    $$
    \mathbb{E}[A] = \frac{1}{1 - \alpha}\sum_{x \in \{0, 1\}^{m+1}} f(x)\pi(x), \qquad \mathbb{E}[B] = \frac{1}{1 - \beta}\sum_{x \in \{0, 1\}^{m+1}} f(x)\pi(x),
    $$

    $$
    \mathbb{E}[C(t)] = \kappa\big(\alpha^{t/\tau}\mathbb{E}[A] - \beta^{t/\tau}\mathbb{E}[B]\big).
    $$

2. *Second moments and cross-moment.* The matrices $I - \alpha P^\top$ and $I - \beta P^\top$ are invertible. Setting $u_\alpha = (I - \alpha P^\top)^{-1} v$ and $u_\beta = (I - \beta P^\top)^{-1} v$,

    $$
    \mathbb{E}[AB] = \frac{1}{1 - \alpha\beta}\left(\sum_{x \in \{0, 1\}^{m+1}} f(x)\big(u_\alpha(x) + u_\beta(x)\big) - \sum_{x \in \{0, 1\}^{m+1}} f(x)^2 \pi(x)\right),
    $$

    $$
    \mathbb{E}[A^2] = \frac{1}{1 - \alpha^2}\left(\sum_{x \in \{0, 1\}^{m+1}} 2 f(x) u_\alpha(x) - \sum_{x \in \{0, 1\}^{m+1}} f(x)^2 \pi(x)\right),
    $$

    $$
    \mathbb{E}[B^2] = \frac{1}{1 - \beta^2}\left(\sum_{x \in \{0, 1\}^{m+1}} 2 f(x) u_\beta(x) - \sum_{x \in \{0, 1\}^{m+1}} f(x)^2 \pi(x)\right),
    $$

    and for every $t \in [0, \tau]$,

    $$
    \mathbb{E}[C(t)^2] = \kappa^2\Big(\alpha^{2t/\tau}\mathbb{E}[A^2] - 2\alpha^{t/\tau}\beta^{t/\tau}\mathbb{E}[AB] + \beta^{2t/\tau}\mathbb{E}[B^2]\Big).
    $$

## Depends on

- [One-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md)

## Proof depends on

- [One-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md)

## Proof sketch

Stationarity gives the joint distributional fixed-point relations $(A, B) =_{\mathrm{d}} (\alpha A + f(X_1),\ \beta B + f(X_1))$. Taking expectations yields part 1. For part 2, multiplying $A_{-\infty, 1} = \alpha A + f(X_1)$ by $\mathbf{1}_{X_1 = x}$, taking expectations, and conditioning on $X_0$ shows that $u_\alpha(x) = \mathbb{E}[A\,\mathbf{1}_{X_0 = x}]$ satisfies $(I - \alpha P^\top) u_\alpha = v$ (invertible since $\alpha \in (0, 1)$ and $P$ is row-stochastic), and similarly $u_\beta(x) = \mathbb{E}[B\,\mathbf{1}_{X_0 = x}]$ satisfies $(I - \beta P^\top) u_\beta = v$. Hence

$$
\alpha\,\mathbb{E}[A f(X_1)] = \sum_x f(x)\big(u_\alpha(x) - f(x)\pi(x)\big), \qquad \beta\,\mathbb{E}[B f(X_1)] = \sum_x f(x)\big(u_\beta(x) - f(x)\pi(x)\big).
$$

Substituting into

$$
\mathbb{E}[AB] = \frac{1}{1 - \alpha\beta}\Big(\alpha\,\mathbb{E}[A f(X_1)] + \beta\,\mathbb{E}[B f(X_1)] + \mathbb{E}[f(X_1)^2]\Big)
$$

yields $\mathbb{E}[AB]$; setting $\beta = \alpha$ or $\alpha = \beta$ gives $\mathbb{E}[A^2]$ and $\mathbb{E}[B^2]$, and squaring $C(t)$ gives $\mathbb{E}[C(t)^2]$.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "Designing Drug Regimens that Mitigate Nonadherence", *Bulletin of Mathematical Biology* 84(1) (2022), 20, <https://doi.org/10.1007/s11538-021-00976-3>; theorem and proof locators verified in the authors' manuscript arXiv:2108.08358 (2021), Section 3.2 (Theorem 2, Eqs. (32)–(36)) and Appendix (Proof of Theorem 2, Eqs. (66)–(73)), <https://doi.org/10.48550/arXiv.2108.08358>.
