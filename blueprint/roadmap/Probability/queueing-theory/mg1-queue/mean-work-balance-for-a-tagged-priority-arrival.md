# Mean work balance for a tagged priority arrival

Consider a work-conserving M/G/1 queue with independent Poisson streams of rates $\lambda_j>0$, $1\le j\le r$. The service requirements in class $j$ are i.i.d. copies of a nonnegative random variable $B_j$ with $m_j=\mathbb E B_j>0$ and $\mathbb E B_j^2<\infty$. The service marks are independent across classes and independent of the arrival streams. Put $\rho_j=\lambda_j m_j$, $\sigma_i=\sum_{j=1}^i\rho_j$, and $\sigma_0=0$. Assume $\sigma_r<1$. The server never interrupts a service in progress, serves the highest-priority waiting class (class 1 is highest), and serves each class first come first served.

There is a stationary regime with finite mean workload. At a stationary class-$i$ arrival, let $Y_i$ be the remaining service of the customer in service, if any, plus the full service requirements of all waiting customers in classes $1,\dots,i$. If $L_j^q$ is the stationary number waiting in class $j$ and $W_i$ is the tagged customer's time until service starts, then

$$
\mathbb E Y_i=R_*+\sum_{j=1}^i m_j\,\mathbb E L_j^q,\qquad
\mathbb E W_i=\frac{\mathbb E Y_i}{1-\sigma_{i-1}}<\infty,\qquad
R_*:=\frac12\sum_{j=1}^r\lambda_j\mathbb E B_j^2.
$$

Here $R_*$ is the mean *unconditional* remaining service, taken as zero if the server is idle. Its class-$j$ term is $\rho_j\mathbb E R_j$ with $\mathbb E R_j=\mathbb E B_j^2/(2m_j)$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [The workload does not depend on the service order](the-workload-does-not-depend-on-the-service-order.md)
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md)
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md)
- [Little's law](../littles-law/littles-law.md): applied to the class waiting line after finiteness of its mean wait is known.

## Proof

**Stability and integrability.** Write $\Lambda=\sum_j\lambda_j$, and let $B$ have the pooled service law obtained by choosing class $j$ with probability $\lambda_j/\Lambda$. The pooled stream is Poisson with i.i.d. service marks of law $B$. Workload is independent of the work-conserving service order for these inputs. Write $m=\mathbb E B>0$. In units of $m$ for time and work, the arrival rate is $\Lambda m=\sigma_r<1$ and the service law $B/m$ has mean one and finite second moment. Abate–Whitt, §§1–2, Proposition 1(b)–(c) with $k=1$, gives a steady-state workload with finite first moment for this normalized M/G/1 workload; multiplying by $m$ preserves finiteness in the original units. For the full priority queue, the empty state regenerates the system because the future marked Poisson streams are fresh there. Its idle-plus-busy cycles have mean length $1/\Lambda+m/(1-\sigma_r)$ by the pooled M/G/1 busy-period formula (Adan–Resing, (7.21)); workload independence makes the busy periods the same under the priority discipline. Normalizing expected cycle occupation by this finite mean length gives the stationary regime. Its workload marginal is the steady-state workload just identified.

**Work during a tagged wait.** Use time zero for the tagged arrival and reveal service marks of already arrived jobs. Start with a block of length $X_1=Y_i$. At the start of block $k$, its length $X_k$ is known; let $X_{k+1}$ be the sum of all higher-priority service marks arriving during block $k$. An empty block starts no further work. The block endpoints are stopping times: inductively, the next endpoint is the current endpoint plus a nonnegative length measurable there. Fresh marked Poisson increments at the start of a block, conditional on the history there, give

$$
\mathbb E[X_{k+1}\mid\text{history at the start of block }k]=\sigma_{i-1}X_k.
$$

This conditions on the known length, not on the realized number of future arrivals; no density of a service or block length is required. A positive block endpoint has no simultaneous new arrival almost surely, by this same conditional independence. Until the tagged job begins, precisely the initial ahead work and this higher-priority work can delay it: same-class later arrivals cannot overtake it, and no new lower-priority service can start ahead of it. The server cannot run out of work ahead during a positive block, because the length is the amount of work already ahead at its start. At the endpoint the remaining amount ahead is exactly the newly added work, independent of the order in which that work was served. Consequently $W_i=\sum_{k\ge1}X_k$. For an infinite sequence of positive blocks, finite total length would require infinitely many arrivals in bounded time, which cannot occur. Since $Y_i$ is at most the workload just before arrival, PASTA gives $\mathbb E Y_i<\infty$: apply PASTA to bounded workload truncations, whose time averages converge to their stationary means by renewal reward, and then use monotone convergence. Summing the geometric expectations proves the waiting-time identity and its finiteness, without subtracting infinite means.

**Mean work seen at arrival.** The regenerative regime also justifies the time averages of bounded truncations of class waiting counts and remaining service. Applying PASTA to those truncations gives the corresponding stationary arrival means by monotone convergence. Little's law for the class waiting line gives $\mathbb E L_j^q=\lambda_j\mathbb E W_j<\infty$. A waiting job has not yet used any service, and the priority and within-class rules do not inspect its unstarted requirement. Equivalently those independent marks can be revealed at service start without changing the queue order. Thus its contribution, summed over all waiting class-$j$ jobs, has mean $m_j\,\mathbb E L_j^q$. For a completed class-$j$ service of length $b$, the integral of the residual work over its service is $\int_0^b(b-s)\,ds=b^2/2$. Empty-to-empty cycles leave no unfinished services and match long-run completion and arrival rates, so renewal reward gives a class-$j$ residual contribution of $\lambda_j\mathbb E B_j^2/2$. These are exactly the two contributions to $\mathbb E Y_i$.

## Sources

- J. Abate and W. Whitt, “Transient Behavior of the M/G/1 Workload Process,” *Operations Research* 42(4) (1994), 750–764, <https://doi.org/10.1287/opre.42.4.750>. In the [author's June 8, 1992 revision](https://www.columbia.edu/~ww2040/work.pdf), §§1–2, manuscript pp. 6–8, Proposition 1(b)–(c) gives the steady-state workload and its moment criterion for the stable queue, with arbitrary service cdf.
- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.9, pp. 73–75, (7.19) and (7.21) for the busy period, §9.1, pp. 89–91, especially (9.2) for the tagged work blocks and mean wait, and §9.4, p. 94, (9.8) for the workload's independence of the service order and mean work at the server. The block calculation above uses conditional expectations rather than a block-length density.
