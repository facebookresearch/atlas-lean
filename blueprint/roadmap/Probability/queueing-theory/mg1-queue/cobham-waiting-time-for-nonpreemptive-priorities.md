# Cobham's formula for non-preemptive priority queues

Consider a single-server queue with $r$ classes. Class $i$ arrives in an independent Poisson stream of rate $\lambda_i>0$ and has i.i.d. nonnegative service requirements $B_i$ with $0<\mathbb E B_i$ and $\mathbb E B_i^2<\infty$. The service marks are independent across classes and independent of the arrival streams. Set $\rho_i=\lambda_i\mathbb E B_i$, $\sigma_i=\rho_1+\cdots+\rho_i$, and $\sigma_0=0$, and assume $\sigma_r<1$. The server is work-conserving. Class 1 has highest priority; the next customer is the first waiting customer from the highest-priority class present; no service is interrupted. In the stationary regime the mean class-$i$ waiting time and sojourn time are

$$
\mathbb E W_i = \frac{R_*}{(1-\sigma_i)(1-\sigma_{i-1})},\qquad
\mathbb E S_i = \mathbb E W_i+\mathbb E B_i,\qquad
R_*=\frac12\sum_{j=1}^{r}\lambda_j\mathbb E B_j^2.
$$

Equivalently, $R_*=\sum_{j=1}^r\rho_j\mathbb E R_j$, where $\mathbb E R_j=\mathbb E B_j^2/(2\mathbb E B_j)$ is the mean residual conditional on a class-$j$ customer being in service. Even a highest-priority arrival must wait for that residual if a lower-priority service is in progress. Classes with no arrivals can be omitted.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Mean work balance for a tagged priority arrival](mean-work-balance-for-a-tagged-priority-arrival.md)
- [Little's law](../littles-law/littles-law.md)

## Proof depends on

- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): the tagged-work balance uses time-stationary mean counts and the time-stationary residual service.

## Proof

Write $w_i=\mathbb E W_i$. The tagged-work balance supplies a stationary regime and finite means, and gives

$$
(1-\sigma_{i-1}) w_i = R_*+\sum_{j=1}^i \mathbb E L_j^q\,\mathbb E B_j.
$$

Apply Little's law to the waiting line of class $j$, excluding service: $\mathbb E L_j^q=\lambda_j w_j$. Moving the class-$i$ term to the left now gives

$$
(1-\sigma_i) w_i=R_*+\sum_{j<i}\rho_j w_j.
$$

For $i=1$ this is $(1-\rho_1)w_1=R_*$: the highest-priority class waits only for the residual service and its own queued class. For $i>1$, subtract the right side of the corresponding equation at $i-1$ and use $\sigma_{i-1}-\sigma_{i-2}=\rho_{i-1}$. This yields

$$
(1-\sigma_i)w_i=(1-\sigma_{i-2})w_{i-1}.
$$

Thus $(1-\sigma_i)(1-\sigma_{i-1})w_i$ is constant in $i$ and equals $R_*$ at $i=1$. All divisors are positive since $\sigma_r<1$. Sojourn adds the tagged customer's own service time, without interruption. With just one class, the waiting formula reduces to $\lambda_1\mathbb E B_1^2/[2(1-\rho_1)]$.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §9.1, pp. 89–91, (9.1)–(9.4), the highest-priority case, the work balance, and the stationary waiting and sojourn formulas.
