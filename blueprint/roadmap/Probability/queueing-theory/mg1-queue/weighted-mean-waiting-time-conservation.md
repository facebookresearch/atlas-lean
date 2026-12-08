# Weighted conservation of mean waiting times

Consider a single-server queue with finitely many classes, class arrival intensities $\lambda_i>0$ and mean service requirements $\mathbb E_i B_i>0$, where $\mathbb E_i$ denotes the stationary class-arrival expectation. Write $\rho_i=\lambda_i\mathbb E_i B_i$ and assume $\sum_i\rho_i<1$. Compare work-conserving disciplines $P$ that do not interrupt service and choose service order without using unstarted customers' service requirements beyond their class. This includes first come first served, random order and non-preemptive class priorities. The arrival streams need not be Poisson. Classes with zero arrival intensity or zero mean service requirement contribute no weight; the strict comparison concerns the positive-weight classes.

Use the same marked arrivals and service requirements for all the disciplines, with the size-independence hypotheses in the [stationary work decomposition](stationary-work-decomposition-in-a-multiclass-queue.md). Consider stationary queues with a common initial workload in that coupling and a finite mean stationary workload. For the stationary class-$i$ wait $W_i(P)$ from arrival until service starts, the quantity

$$
\sum_i\rho_i\,\mathbb E_i W_i(P)
$$

is independent of $P$. Thus, when one class's mean wait is strictly reduced by changing the discipline, some other class's mean wait must increase. The assertion compares stationary regimes; the load inequality alone is not a claim that a stationary regime with finite mean workload exists for arbitrary arrival streams and disciplines.

## Depends on

- [Stationary work decomposition in a multiclass queue](stationary-work-decomposition-in-a-multiclass-queue.md): the model, the stationary waiting-work and residual-work terms, and the stationary queue-count identity.

## Proof depends on

- [The workload does not depend on the service order](the-workload-does-not-depend-on-the-service-order.md): with the same marked input and common initial work, work-conserving disciplines have the same workload path.

## Proof

Write $V(P)$ for the stationary workload and $R_i$ for the remaining work at a stationary time conditional on the server serving class $i$. The decomposition and stationary queue-count identity give

$$
\sum_i \rho_i\,\mathbb E_i W_i(P)
=\mathbb E V(P)-\sum_i \rho_i\,\mathbb E R_i.
$$

The first term on the right does not depend on the discipline by workload invariance. The second is the same across disciplines, because its class-$i$ term is $\lambda_i\mathbb E_i[B_i^2]/2$ for the common input. The means are finite, so subtraction and comparison are legitimate. Since all weights are positive, lowering a single term without raising any other would strictly lower the sum.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §9.4, pp. 93–95, (9.8) and the conservation law that follows it. Example 9.4.2 applies the law to two non-preemptive priority classes; Example 9.4.1 treats shortest processing time separately by reinterpreting the priority classes.
