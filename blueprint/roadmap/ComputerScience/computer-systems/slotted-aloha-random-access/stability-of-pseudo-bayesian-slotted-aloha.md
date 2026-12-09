# Stability of pseudo-Bayesian slotted Aloha

Rivest's pseudo-Bayesian control, which transmits with probability one over an estimated backlog, keeps slotted Aloha stable for every Poisson arrival rate below $1/e$, even when the arrival rate in the estimator is replaced by the constant $1/e$.

**Model.** Slotted Aloha with infinitely many stations and ternary feedback: at the start of slot $t$, $N_t$ stations have a packet. During slot $t$ a number $A_t$ of new packets is generated, the $A_t$ i.i.d. Poisson with mean $\lambda$. Let $Y_t$ be the number of attempted transmissions in slot $t$ and $Z_t = \min(Y_t, 2)$ the feedback (hole, success, collision), seen by all stations. Then $N_{t+1} = N_t + A_t - 1$ if $Z_t = 1$ and $N_{t+1} = N_t + A_t$ otherwise.

**Control.** All stations hold a common estimate $\hat N_t \ge 1$ of $N_t$, initialized at an integer. In slot $t$ each station with a packet transmits with probability $1/\hat N_t$, independently of the others and of the past given $\hat N_t$. With a constant $\hat\lambda > 0$ (an estimate of $\lambda$), the estimate is updated by

$$\hat N_{t+1} = \begin{cases} \max\{1,\ \hat N_t + \hat\lambda - 1\}, & Z_t \in \{0, 1\},\\ \hat N_t + \hat\lambda + (e-2)^{-1}, & Z_t = 2. \end{cases}$$

Then $X_t = (N_t, \hat N_t)$ is a Markov chain on a countable state space.

**Theorem (Tsitsiklis).** If $0 < \lambda < e^{-1}$, $0 < \hat\lambda \le e^{-1}$ and $\lambda \le \hat\lambda$, then $X_t$ is geometrically ergodic. Following the source, a Markov chain on a countable state space is geometrically ergodic when it is irreducible and aperiodic and, for some state $x$, the return time $\tau = \min\{t > 0 : X_t = x\}$ is exponential-type, that is $\mathbb{E}[e^{d\tau}] \le D$ for some constants $d > 0$ and $D$, from every initial state. In particular, with $\hat\lambda = e^{-1}$ the scheme is stable for every arrival rate $\lambda < e^{-1}$, with no estimate of $\lambda$ needed; and with $\hat\lambda = \lambda$ (known arrival rate) it is stable for every $\lambda < e^{-1}$.

*Why $1/e$.* When the backlog is large and estimated correctly, the attempt rate is about one per slot, so by the Poisson approximation idles, successes and collisions occur with probabilities about $1/e$, $1/e$ and $(e-2)/e$; subtracting 1 on idles and adding $(e-2)^{-1}$ on collisions balances the estimate on average, and the backlog drifts down at about $\lambda - 1/e < 0$.

*Boundaries.* The theorem needs $\hat\lambda \ge \lambda$; the source gives only a heuristic suggesting instability when $\hat\lambda$ is below $\lambda$ by more than a threshold, and nothing is proved for estimators of $\lambda$ formed on line. Rates of $e^{-1}$ or more are excluded: no strategy in which all stations use the same transmission probability achieves throughput $e^{-1}$ or more. The textbook form of the update floors the estimate at $\lambda$ instead of $1$, and regards new arrivals as backlogged on arrival; the theorem is stated for the form above. Stability here is a property of the idealized collision channel with perfect ternary feedback.

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Aloha throughput under Poisson attempts](aloha-throughput-under-poisson-attempts.md)

## Proof depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Aloha throughput under Poisson attempts](aloha-throughput-under-poisson-attempts.md)

## Expansion

Outline of the source's proof (a Lyapunov-drift argument): (1) Compute from binomial probabilities the expected one-step changes $c(N, \hat N) = \mathbb{E}[N_{t+1} - N_t \mid X_t = (N, \hat N)]$ and $d(N, \hat N) = \mathbb{E}[\hat N_{t+1} - \hat N_t \mid X_t]$. (2) Approximate them, for large backlogs, by functions of $a = N/\hat N$ through the Poisson limit of the number of attempts, and show that the estimation error $\hat N_t - N_t$ is pulled toward a bounded region while, near the diagonal, $N_t$ drifts down at a rate close to $\lambda - e^{-1} < 0$ (here $\lambda \le \hat\lambda \le e^{-1}$ is used). (3) Combine both drifts in a Lyapunov function whose increments are exponential-type and whose conditional drift is at most $-\epsilon < 0$ outside a bounded set. (4) A supermartingale lemma (Proposition 2.1 of the source, from earlier work it cites) then makes the hitting time of the bounded set exponential-type, and irreducibility and aperiodicity give geometric ergodicity. The full estimates are in Section III of the source.

## Sources

- J. N. Tsitsiklis, "Analysis of a multiaccess control scheme", *IEEE Transactions on Automatic Control* AC-32(11) (November 1987), 1017–1020; author's copy: <https://www.mit.edu/~jnt/Papers/J017-87-multiaccess.pdf>. Section I (model, transmission probability $1/\hat N_t$, update rules (1.1)–(1.2), summary of results (a)–(b)), Section II (exponential-type random variables, and geometric ergodicity defined for an irreducible aperiodic Markov chain on a countable state space), Section III, Theorem 3.1.
- D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Chapter 4 ("Multiaccess Communication"); chapter text published by the first author: <https://web.mit.edu/dimitrib/www/Multiaccess_Data_Nets.pdf>. Section 4.2.3 ("Stabilized Slotted Aloha", pp. 282–285): stability and maximum stable throughput, Rivest's pseudo-Bayesian algorithm with update (4.7), the drift heuristic of Fig. 4.5, and the report that with the fixed value $1/e$ stability holds for all $\lambda < 1/e$.
