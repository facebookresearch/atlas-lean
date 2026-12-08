# Stationary work decomposition in a multiclass queue

Consider a stationary single-server queue with finitely many customer classes, positive arrival intensities $\lambda_i$, and service at unit speed without interruption. The class arrival streams need not be Poisson. There is no loss of customers, and every customer starts service after a finite wait. Given the arrival times and classes, the service requirements are independent, and the requirement of a class-$i$ customer has the law of a nonnegative random variable $B_i$ with positive finite mean. The discipline chooses the next customer without using the service requirements of customers not yet started, or information about those requirements other than class. Assume the stationary workload has finite mean.

Write $\mathbb E_i$ for expectation at a stationary class-$i$ arrival (its Palm law), $W_i$ for its wait before service, and $L_i^q$ for the number of class-$i$ customers waiting, excluding service, at a stationary time. At a stationary time let $V$ be the total unfinished work. With $\rho_i=\lambda_i\mathbb E_i B_i$, the probability that the server is serving class $i$ is $\rho_i$. If $R_i$ is its remaining work conditional on being in class-$i$ service at that time, then

$$
\begin{aligned}
\mathbb E L_i^q &= \lambda_i\mathbb E_i W_i, \\
\mathbb E V &= \sum_i \mathbb E L_i^q\,\mathbb E_i B_i + \sum_i \rho_i\,\mathbb E R_i, \\
\rho_i\,\mathbb E R_i &= \frac{\lambda_i}{2}\mathbb E_i[B_i^2].
\end{aligned}
$$

Here $R_i$ is observed in service at a time, not at a customer's arrival. Its mean depends on the class service law, not on the service order.

## Proof

Use the stationary class-$i$ arrival process and mark an arrival with its wait $w$ and service requirement $b$. At age $u$ after arrival, its contribution to the queue count is $\mathbf{1}_{\{0\le u<w\}}$. Its work in the queue is $b$ times that indicator. Its work at the server is $b-(u-w)$ on $w\le u<w+b$, and zero otherwise. The integrals of these contributions over age are $w$, $bw$ and $b^2/2$. The integral of the indicator that this job is in service is $b$. Each formula uses the actual service interval of that customer; no assumption on arrivals seeing time averages is needed.

Campbell's formula for the stationary marked arrivals gives each stationary mean contribution as $\lambda_i$ times its mean age integral under the class-$i$ arrival law. In particular this gives the stationary version of Little's law for the queue count. The mark $W_i$ is determined before the customer's own service requirement is used: holding the other requirements, arrival data and the discipline's independent random choices fixed, varying that customer's requirement cannot change decisions before the customer starts service. Thus $\mathbb E_i[B_i W_i]=\mathbb E_i B_i\,\mathbb E_i W_i$. The server serves at most one job at a time, so the mean class service indicator is its busy fraction, and the unconditional mean class work at the server is $\rho_i\mathbb E R_i$. Summing the waiting and in-service contributions gives the decomposition. The nonnegative Campbell identities also hold for extended means; the finite mean workload and the positive class rates and mean service requirements make the displayed means finite.

The [sample-path form of Little's law](../littles-law/littles-law.md) relates time and customer averages when their limits exist. The stationary expectation identity used here is a different form of the same relation.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- State the stationary marked arrival formula for a nonnegative age-dependent contribution, with the mark law sampled at the class-$i$ events.
- Establish that the wait before service is independent of the customer's own requirement under the class law and the stated size-blind discipline.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §9.4, pp. 93–94, especially (9.8) for waiting and residual work under a service order independent of job sizes.
- J.-Y. Le Boudec, *Performance Evaluation of Computer and Communication Systems*, author's version 2.3.2, July 26, 2026, <https://leboudec.github.io/perfeval/book/perf.pdf>, §§7.2.2 and 7.3.2, (7.22), (7.38)–(7.40), and Theorems 7.5–7.6, for event-sampled Palm means, the stationary marked load identity and stationary Little's law.
