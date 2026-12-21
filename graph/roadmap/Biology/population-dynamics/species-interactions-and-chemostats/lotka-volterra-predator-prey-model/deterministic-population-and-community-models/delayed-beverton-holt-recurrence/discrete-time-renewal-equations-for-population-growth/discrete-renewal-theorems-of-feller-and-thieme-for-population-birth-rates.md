# Discrete renewal theorems of Feller and Thieme for population birth rates

**Scalar renewal equation.** Let $b(t)$ be the number of births at time $t \in \mathbb N$ and $k(s)$ the expected number of offspring produced at age $s \ge 1$ by an individual born at time $0$. Births satisfy

$$b(t) = \sum_{s=1}^t k(s)\,b(t-s) + g(t), \qquad t \in \mathbb N, \quad b(0) = g(0),$$

where $g(t) \ge 0$ collects births from individuals present before time $0$. Assume

- A1: $k(t) \ge 0$ for all $t$, with strict inequality for some $t$;
- A2: $\mathcal R_0 = \sum_{t\ge1} k(t) < \infty$ (the basic reproduction number: expected lifetime offspring);
- A3: $\{k(t)\}$ is not periodic (the gcd of the ages with $k(t) > 0$ is $1$).

With the $z$-transform $\bar k(z) = \sum_{s\ge1} k(s)z^{-s}$, the Euler–Lotka equation is $\bar k(z) = 1$; for $\mathcal R_0 > 1$ it has a unique positive real root $\rho > 1$ (the asymptotic growth factor per time step).

**Theorem (Feller).** Under A1–A3, with $g \ge 0$ and $\sum_t g(t) < \infty$:
1. If $\mathcal R_0 < 1$: $b(t) \to 0$ and $\sum_{t\ge0} b(t) = \bar g(1)/(1 - \mathcal R_0)$.
2. If $\mathcal R_0 = 1$: $b(t) \to \bar g(1)\big/\sum_{s\ge1} s\,k(s)$.
3. If $\mathcal R_0 > 1$: $\rho^{-t}b(t) \to \bar g(\rho)\big/\sum_{s\ge1} s\,k(s)\rho^{-s}$.

**Theorem (Thieme, systems).** For a vector of births by birth state $B(t) \in \mathbb R^m$ with $m \times m$ matrix kernel $K(s)$ ($K(0) = 0$) and input $G(t) \ge 0$,

$$B(t) = \sum_{s=1}^t K(s)B(t-s) + G(t), \qquad t \in \mathbb N, \quad B(0) = G(0),$$

write $\bar K(z) = \sum_{s\ge1} K(s)z^{-s}$ and $\bar G(z) = \sum_{t\ge0} G(t)z^{-t}$, use the $\ell_1$ norm on $\mathbb R^m$ and its operator norm on matrices, and let the resolvent $R$ be defined by $R = K * R + K$, that is $R(t) = \sum_{s=1}^{t-1} K(s)R(t-s) + K(t)$. Assume

- A4: $K(t) \ge 0$ entrywise for all $t$, and $K(t) \ne 0$ for some $t$;
- A5: $\sum_t \|K(t)\| < \infty$;
- A6: $R(t_0) \gg 0$ (all entries positive) for some $t_0$;
- A7: $R(t_1) \ne 0$ and $R(t_2) \ne 0$ for some $t_1, t_2$ with $\gcd(t_1, t_2) = 1$;

and $\|G(t)\| \le M$ for all $t$. If $\mathcal R_0 = r(\bar K(1)) > 1$, the Euler–Lotka condition "$\bar K(\rho)$ has spectral radius $1$" has a unique positive real solution $\rho > 1$, and

$$\rho^{-t}B(t) \to c\,\Phi, \qquad c = \frac{\Psi\,\bar G(\rho)}{\Psi\big(\sum_{s\ge1} s\rho^{-s}K(s)\big)\Phi},$$

where $\Phi$ ($\|\Phi\| = 1$) and $\Psi$ ($\Psi\Phi = 1$) are the right and left positive eigenvectors of $\bar K(\rho)$ for eigenvalue $1$. Thus the birth-state composition converges to $\Phi$, the stable birth-state distribution, and $\Psi$ weights initial contributions by their reproductive value.

## Remarks

**The source's version.** Theorem 2.5 states that the Euler-Lotka equation (2.11) has exactly one real solution $\rho$, which satisfies either $1< \rho < {\mathcal R}_0$ or $\rho = 1 = {\mathcal R}_0$, and it assumes only $\|G(t)\| \le M$ for the input, also when $\mathcal R_0 = 1$. As printed, it fails: see the Expansion.

## Expansion

- Check (derived, not stated in the source) that the printed range misses the case $\rho = \mathcal R_0 > 1$, which occurs exactly when $K(s) = 0$ for all $s \ge 2$, for instance $m = 2$ with $K(1)$ having diagonal entries $2$ and off-diagonal entries $1$; otherwise $1 < \rho < \mathcal R_0$.
- Check (derived, not stated in the source) that for $\mathcal R_0 = 1$ a bounded input does not suffice, for instance $m = 1$, $K(1) = 1$, $K(s) = 0$ for $s \ge 2$ and $G \equiv 1$, and prove the convergence for $\mathcal R_0 = 1$ under $\sum_t \|G(t)\| < \infty$.

## Depends on

- [Discrete Euler–Lotka equation](../../../../../structured-population-models-and-demography/leslie-matrix-model/sum-fertility-mul-survivorship-div-pow-e.md)

## Related topics

- [Euler–Lotka equation and the reproduction number](../../../../../../epidemiology/reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/README.md)

## Sources

- B. Boldin, O. Diekmann and J. A. J. Metz, "Population growth in discrete time: a renewal equation oriented survey", *Journal of Difference Equations and Applications* 30 (2024), 1062–1090, <https://doi.org/10.1080/10236198.2023.2265499>; author version arXiv:2306.09193 (version of 21 September 2023), §2.1 (assumptions A1–A3, eqs. (2.2), (2.4), (2.7)–(2.8), Theorem 2.1 (Feller's Renewal Theorem)) and §2.2 (assumptions A4–A7, Remark 2.4, eqs. (2.11)–(2.13), (2.16)–(2.18), Theorem 2.5 (Thieme's Renewal Theorem), eqs. (2.19a)–(2.19b)).
