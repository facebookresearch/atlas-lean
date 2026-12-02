# Bank-run game with loan monitoring

A bank has deposits $D > 0$, liquid assets $L \ge 0$ and loans $I > 0$, with gross deposit rates $r_D \ge 1$ at date $2$ and $R_D$ at date $3$ and gross loan rate $R_I$. A fraction $\delta \in (0, 1)$ of depositors are impatient and withdraw at date $2$; patient depositors choose whether to withdraw at date $2$ or wait. Loans can be liquidated at date $2$ at the value $\xi$ per unit, where $\xi$ is uniformly distributed on $[\underline\xi, \bar\xi]$ with $0 < \underline\xi < \bar\xi$; parameters satisfy $\bar\xi < R_I r_D/R_D$, an assumption of the source also stated on the uniqueness page, so that $R_I r_D - \xi R_D > 0$ for every $\xi$. Loans repay at date $3$ with probability $\omega \in (0, 1)$, provided the banker pays a monitoring cost $X \ge 0$.

If $\lambda$ is the fraction of depositors who withdraw at date $2$, the bank can serve in full at most the fraction

$$
\theta(\xi) = \frac{\xi I + L}{D r_D}
$$

of depositors, and when it does not fail it recalls the fraction $y(\xi, \lambda) = \max\{(\lambda D r_D - L)/(\xi I), 0\}$ of its loans. The banker monitors if and only if $\omega\bigl[(1 - y(\xi, \lambda)) I R_I - (1 - \lambda) D R_D\bigr] \ge X$; when the recall is positive, substituting $y = (\lambda D r_D - L)/(\xi I)$ and multiplying by $\xi > 0$ turns this condition into $\lambda D(R_I r_D - \xi R_D) \le (\xi I + L)R_I - \xi(D R_D + X/\omega)$, and dividing by the positive coefficient $D(R_I r_D - \xi R_D)$ shows that it holds exactly for $\lambda \le \hat\lambda(\xi)$, where

$$
\hat\lambda(\xi) = \frac{(\xi I + L)R_I - \xi(D R_D + X/\omega)}{D(R_I r_D - \xi R_D)}.
$$

A patient depositor's payoff from waiting rather than withdrawing is

$$
\nu(\xi, \lambda) = \begin{cases} \omega D R_D - D r_D & \text{if } \delta \le \lambda \le \hat\lambda(\xi), \\ -D r_D & \text{if } \hat\lambda(\xi) < \lambda \le \min\{\theta(\xi), 1\}, \\ -(\xi I + L)/\lambda & \text{if } \min\{\theta(\xi), 1\} < \lambda \le 1, \end{cases}
$$

with $\omega R_D > r_D$. Each patient depositor $i$ observes $x_i = \xi + \varepsilon_i$, where the $\varepsilon_i$ are independent and uniform on $[-\varepsilon, \varepsilon]$. Under a common threshold strategy $x^*$, the fraction withdrawing is $\lambda(\xi, x^*) = 1$ for $\xi < x^* - \varepsilon$, $\delta + (1 - \delta)(x^* - \xi + \varepsilon)/(2\varepsilon)$ for $|\xi - x^*| \le \varepsilon$, and $\delta$ for $\xi > x^* + \varepsilon$. The lower and upper dominance cutoffs are

$$
\xi_{ld} = \frac{\delta D r_D - L}{I - (1 - \delta)D R_D/R_I - X/(\omega R_I)}, \qquad \xi_{ud} = \frac{D r_D - L}{I - X/(\omega R_I)},
$$

the values of $\xi$ at which the monitoring condition binds for $\lambda = \delta$ and $\lambda = 1$.

## Depends on

No page of this wiki. The definition uses only standard objects: the uniform distribution, independent signals and expectation.

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- A. K. Kashyap, D. P. Tsomocos and A. P. Vardoulakis, "Optimal Bank Regulation in the Presence of Credit and Run Risk", *Journal of Political Economy* 132(3):772–823, 2024, [doi:10.1086/726909](https://doi.org/10.1086/726909), Sections 2.1, 2.3 and 2.4, equations (10)–(12), (14)–(15), (18)–(19) and (21); locators refer to the accepted manuscript deposited in the Oxford repository.
