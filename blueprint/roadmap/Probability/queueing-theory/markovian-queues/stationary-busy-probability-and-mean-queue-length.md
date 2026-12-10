# All servers busy and mean number waiting in the stationary M/M/s queue

Let $s\ge 1$ be an integer, let $\mu>0$ be the service rate per server, and let $0\le\lambda<s\mu$ be the arrival rate. Write $a=\lambda/\mu$ and $\rho=\lambda/(s\mu)$. At a fixed time in equilibrium the number $X$ in the system has law $\pi$, the M/M/$s$ balance distribution. All servers are busy when $X\ge s$, while the number waiting, excluding those in service, is $L_q=\max(X-s,0)$. The two stationary quantities are

$$
\Pi_W:=P_\pi(X\ge s)=\sum_{n\ge s}\pi_n
=\frac{a^s/[s!(1-\rho)]}{\displaystyle\sum_{k=0}^{s-1}a^k/k!+a^s/[s!(1-\rho)]},
\qquad
E_\pi[L_q]=\sum_{n\ge s}(n-s)\pi_n=\Pi_W\frac{\rho}{1-\rho}.
$$

Indeed, $\pi_{s+j}=\pi_s\rho^j$ for $j\ge 0$. Summing the geometric tail gives $\Pi_W=\pi_s/(1-\rho)$; weighting its terms by $j$ gives $E_\pi[L_q]=\pi_s\rho/(1-\rho)^2$. At $\lambda=0$ the stationary system is empty and both quantities are zero. Neither quantity samples the queue at arrival times.

## Depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): the normalized masses and their geometric tail.

## Proof depends on

- [Time averages of the stable M/M/s queue-length process](time-averages-of-the-mms-queue-length-process.md): identifies the balance law as the stationary law of the process.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), Eindhoven University of Technology lecture notes, §§5.1–5.2, formulas (5.1)–(5.3).
