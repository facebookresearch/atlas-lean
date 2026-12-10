# Linear chain trick for dwell times given by Poisson-process $k$-th event times with time-varying rate

**Setting.** Let $k \ge 1$, $x_0, y_0 \ge 0$, and let the rate $r$ and the inflows $\mathcal I_X, \mathcal I_Y$ be nonnegative on $[0, \infty)$ and integrable on every $[0, T]$. Write $m(t,\tau) = \int_\tau^t r(s)\,ds$,

$$ u_j(t,\tau) = \frac{m(t,\tau)^{j-1}}{(j-1)!}\,e^{-m(t,\tau)} \ (j \ge 1), \qquad \mathcal S^k(t,\tau) = \sum_{j=1}^k u_j(t,\tau), \qquad h^k(t,\tau) = r(t)\,u_k(t,\tau). $$

Let the survival function $S_Y(t,\tau)$ of the state Y be measurable in $\tau \in [0, t]$ for each $t \ge 0$, take values in $[0, 1]$ for $0 \le \tau \le t$, satisfy $S_Y(\tau,\tau) = 1$, and be nonincreasing in $t \ge \tau$. A *solution* of $\dot f = v$ from $f(a) = b$ is a function $f$ with $f(a) = b$ that is absolutely continuous on every $[a, T]$ and has derivative $v(t)$ for almost every $t > a$. The *mean-field equations* for $(x, y)$ require, for every $t \ge 0$, that the integrands below be integrable on $[0, t]$ and that

$$ x(t) = x_0\,\mathcal S^k(t,0) + \int_0^t \mathcal I_X(s)\,\mathcal S^k(t,s)\,ds, \qquad y(t) = y_0 S_Y(t,0) + \int_0^t \Big(\mathcal I_Y(\tau) + x_0 h^k(\tau,0) + \int_0^\tau \mathcal I_X(s)\,h^k(\tau,s)\,ds\Big) S_Y(t,\tau)\,d\tau. $$

A *stage chain* is a family $x_1, \dots, x_k$ of solutions of

$$ \dot x_1 = \mathcal I_X(t) - r(t)\,x_1, \quad x_1(0) = x_0, \qquad \dot x_j = r(t)\,(x_{j-1} - x_j), \quad x_j(0) = 0 \quad (2 \le j \le k). $$

**Theorem (extended linear chain trick).** Under these assumptions:

1. for every $\tau \ge 0$, $t \mapsto u_1(t,\tau)$ solves $\dot u = -r(t)\,u$ from $u(\tau) = 1$, and for every $j \ge 2$, $t \mapsto u_j(t,\tau)$ solves $\dot u = r(t)\,(u_{j-1}(t,\tau) - u)$ from $u(\tau) = 0$;
2. $(x, y)$ satisfies the mean-field equations if and only if there is a stage chain with $x(t) = \sum_{j=1}^k x_j(t)$ for $t \ge 0$ and, for every $t \ge 0$, $(\mathcal I_Y(\tau) + r(\tau)\,x_k(\tau))\,S_Y(t,\tau)$ integrable on $[0, t]$ with $y(t) = y_0 S_Y(t,0) + \int_0^t \big(\mathcal I_Y(\tau) + r(\tau)\,x_k(\tau)\big) S_Y(t,\tau)\,d\tau$;
3. every stage chain satisfies, for $1 \le j \le k$ and $t \ge 0$, that $\mathcal I_X(s)\,u_j(t,s)$ is integrable on $[0, t]$, that $x_j(t) = x_0\,u_j(t,0) + \int_0^t \mathcal I_X(s)\,u_j(t,s)\,ds$, and that $x_j(t) \ge 0$;
4. if $\mu \ge 0$ is integrable on every $[0, T]$ and $S_Y(t,\tau) = e^{-\int_\tau^t \mu(s)\,ds}$ for $0 \le \tau \le t$, then for every stage chain the integrability and the integral equation for $y$ in item 2 hold if and only if $y$ solves $\dot y = \mathcal I_Y(t) + r(t)\,x_k - \mu(t)\,y$ from $y(0) = y_0$.

## Remarks

The source's claims beyond the statement above. In the preprint arXiv:1808.07571v1, Hurtado and Kirosingh write: "The k th event time distribution under a Poisson process with rate r(t), starting from some time τ < t has a density function ($h^k_r$), survival function ($S^k_r$), and CDF ($H^k_r \equiv 1 - S^k_r$) given by" their Eqs. (8) (Section 2.1), and "Since homogeneous Poisson processes are a special case of nonhomogeneous Poisson processes" (Section 2.1); "Recall that an Erlang(r, k) distribution models the time until the k th event under a homogeneous Poisson process with rate r." (Section 1). For the Erlang case they read the stages probabilistically: "each particle is in exactly one of k sub-states of X=X1 ∪ · · · ∪Xk where a particle is in state Xi if it is waiting for the ith event to occur." (Section 1). Their Definition 1 (Section 3.1.2), the weak memorylessness property, reads: "If the event has not occurred by time s > τ the distribution of the remaining time Ts ≡ T − s | T > s follows a shifted but otherwise identical Poisson process 1st event time distribution". After Theorem 3 they add: "As in previous cases, the y(t) equation (37c) may be further reduced to ODEs, e.g., according to Corollary 1." (Section 3.4).

## Sources

- P. J. Hurtado and A. S. Kirosingh, "Generalizations of the 'Linear Chain Trick': Incorporating more flexible dwell time distributions into mean field ODE models", *Journal of Mathematical Biology* 79 (2019), 1831–1883, <https://doi.org/10.1007/s00285-019-01412-w>; preprint arXiv:1808.07571v1 (2018), <https://doi.org/10.48550/arXiv.1808.07571>, with the same section, lemma and theorem numbering: Section 3.4, Lemma 2 and Theorem 3; Section 3.1.2, Definition 1; Section 3.3, Corollary 1. The quotations under Remarks, with their equation numbers, are from the preprint, Sections 1, 2.1, 3.1.2 and 3.4.
