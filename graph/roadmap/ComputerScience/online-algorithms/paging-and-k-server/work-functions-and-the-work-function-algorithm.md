# Work functions of the k-server problem

Consider the [$k$-server problem](the-k-server-problem.md), $k \ge 1$, on a metric space with finitely many points, with initial configuration $C_0$ and requests $r_1, r_2, \dots$, and write $d$ for the matching distance between configurations. The *work function* after the requests $r_1, \dots, r_t$ is the function $w_t$ on configurations defined by $w_0(X) = d(C_0, X)$ and, for each $t \ge 1$ and configuration $X$,

$$w_t(X) = \min_{Y \ni r_t} \big( w_{t-1}(Y) + d(Y, X) \big),$$

where the minimum is over the configurations $Y$ with a server at $r_t$.

## Remarks

Each $w_t$ is $1$-Lipschitz for the matching distance, $|w_t(X) - w_t(Y)| \le d(X, Y)$ ([page](abs-work-fn-sub-le-match-dist.md)), and the offline optimum after $t$ requests is $\min_X w_t(X)$ ([page](opt-cost-eq-of-real-min-work-fn.md)).

The source's claims beyond the statement above. On the meaning of the work function: "the work function $w_t$ at time $t$ is the function that maps any configuration $C$ to the minimal cost of serving the first $t$ requests and subsequently ending in configuration $C$." (Section 2.) On the work function algorithm: "The work function algorithm (WFA) selects $C_t \ni r_t$ so as to minimize $d(C_{t-1}, C_t) + w_t(C_t)$, with ties broken arbitrarily." (Section 2.) On its competitiveness, see [The work function algorithm is $(2k-1)$-competitive](../work-function-analysis-of-k-server/wfa-is-2k-minus-1-competitive.md); the source writes: "Significant progress was made by Koutsoupias and Papadimitriou [KP95], showing that a competitive ratio of $2k - 1$ is achievable on general metric spaces." (Section 1.) On the update rule: "For $w \in \mathcal W_M$ and $r \in M$, the updated work function $w \wedge r \in \mathcal W(r)$ is defined by $w \wedge r(C) = \min_{X \ni r} w(X) + d(X, C)$. It is easy to see that $w_t = w_{t-1} \wedge r_t$." (Section 2.)

## Sources

- C. Coester and E. Koutsoupias, "Towards the k-server conjecture: A unifying potential, pushing the frontier to the circle", *Proceedings of the 53rd Annual ACM Symposium on Theory of Computing (STOC 2021)*, arXiv:2102.10474v1: Section 2, "The work function algorithm (WFA)" (the work function $w_t(C)$ as the minimal cost of serving the first $t$ requests and ending in $C$, written as the minimum of $\sum_{\tau \le t} d(C_{\tau-1}, C_\tau) + d(C_t, C)$ over configurations with $r_\tau \in C_\tau$), "Fundamentals about work functions" (every work function is $1$-Lipschitz, by the triangle inequality) and the update rule $w_t = w_{t-1} \wedge r_t$.
