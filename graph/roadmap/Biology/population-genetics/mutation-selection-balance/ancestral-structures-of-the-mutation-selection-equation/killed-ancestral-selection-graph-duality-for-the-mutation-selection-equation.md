# Killed ancestral selection graph duality for the mutation–selection equation

**Setting.** Let $s \ge 0$, $u > 0$ and $\nu_0 \in [0, 1]$, with $\nu_1 = 1 - \nu_0$. In the motivating example of a two-type haploid Moran population of size $N$, type-0 (fit) individuals reproduce at rate $1+s$ and type-1 (unfit) individuals at rate $1$, the offspring replacing an individual chosen uniformly; every individual mutates at rate $u$ to type $i$ with probability $\nu_i$. Let $y$ solve the **mutation–selection equation**

$$\frac{dy}{dt} = -s\,y(1-y) - u\nu_0\,y + u\nu_1(1-y)$$

on $[0, \infty)$. For the limit, let $X^N=(X^N_0,X^N_1)$ be any count processes that almost surely solve the Moran random time-change equations with parameter $N$ and unit-rate Poisson drivers, not necessarily independent. The counts need not sum to $N$. Keep the parameters and time scale fixed as $N\to\infty$. If $(X^N_0(0)/N,X^N_1(0)/N)$ converges in outer probability to $(1-y(0),y(0))$, then $X^N_1(t)/N$ converges to $y(t)$ uniformly on compact time intervals in outer probability: for each $T\ge0$ and $\varepsilon>0$ the outer probability that some $t\in[0,T]$ satisfies $|X^N_1(t)/N-y(t)|\ge\varepsilon$ tends to zero. The right-hand side is the Riccati field $s y^2 - (s+u)y + u\nu_1$, and

$$\bar y = \frac12\Big(1 + \frac{u}{s} - \sqrt{\Big(1-\frac{u}{s}\Big)^2 + 4\nu_0\frac{u}{s}}\Big) \ (s > 0), \qquad \bar y = \nu_1 \ (s = 0)$$

is an equilibrium in $[0, 1]$. It is Lyapunov stable for the solutions started in $[0,1]$ and attracts those that start near it, and it is the only equilibrium in $[0,1]$ that is Lyapunov stable for these solutions.

**Killed ASG.** Starting from $n$ lines, each line independently branches at rate $s$, is pruned (removed) at rate $u\nu_1$, and at rate $u\nu_0$ per line (total rate $R\,u\nu_0$ when there are $R$ lines) the whole process is sent to a cemetery state $\Delta$. Let $R_r \in \mathbb{N}_0 \cup \{\Delta\}$ be its line count, with the convention $y_0^{\Delta} = 0$. Its laws $P(R_r = m \mid R_0 = n)$, $m \in \mathbb N_0$, are the solutions of the forward equations of this chain, which exist and are unique for every $n$; the cemetery carries the remaining mass.

**Theorem (duality).** For all $n$, every solution $y$ with $y(0) = y_0 \in [0,1]$, and $t \ge 0$,

$$y(t)^n = E\big[y_0^{R_t} \mid R_0 = n\big].$$

Consequently $E[\bar y^{R_r} \mid R_0 = n] = \bar y^n$ for every $r \ge 0$, and the probability of absorption in $0$ is a power of the equilibrium:

$$P(R_r = 0 \mid R_0 = n) \to \bar y^{\,n} \qquad (r \to \infty).$$

**Absorption (error threshold).** For $n \ge 1$ lines:

1. If $\nu_0 = 1$, then $\bar y = 0$ and $\sum'_{m} P(R_r = m \mid R_0 = n) \to 0$, where $\sum'$ is the sum of a summable family and is $0$ for a family that is not summable.
2. If $\nu_0 \in (0,1)$, then $\sum'_{m} P(R_r = m+1 \mid R_0 = n) \to 0$, with $\sum'$ as in case 1.
3. If $\nu_0 = 0$ and $u < s$, then $\bar y = u/s < 1$, $P(R_r = 0) \to (u/s)^n < 1$, $P(R_r = \Delta) = 0$ for every $r$, and $P(1 \le R_r \le K) \to 0$ for every $K$: $R$ is absorbed in $0$ with probability $(u/s)^n < 1$, and the rest of its mass leaves every finite set (the stable equilibrium has positive fit frequency).
4. If $\nu_0 = 0$ and $u \ge s$, then $\bar y = 1$ and $P(R_r = 0) \to 1$: $R$ is absorbed in $0$ almost surely (the fit type is lost).

The transition at $u = s$ for unidirectional mutation is the error threshold, seen genealogically as the line count switching from survival with positive probability to almost sure absorption in $0$.

## Remarks

The source's claims beyond the statement above. They concern the process and its paths, while the theorem above speaks only of expectations and probabilities at fixed times and of their limits.

- With the Markov property, the identity $E[\bar y^{R_r} \mid R_0 = n] = \bar y^n$ makes $(\bar y^{R_r})_{r \ge 0}$ a martingale (arXiv:1710.04573v2, Section 4, Corollary 4, p. 10).
- The equilibrium $\bar y$ is the probability that the process started from one line is eventually absorbed in $0$ (Corollary 6, Eq. (4.6), p. 10); above it is the limit of $P(R_r = 0 \mid R_0 = 1)$.
- In case 3, on the event that $R$ is not absorbed in $0$, its number of lines tends to infinity almost surely (Lemma 5 (iii), p. 10); above, the remaining mass leaves every finite set.

The source notes, after Definition 1, that the states $0$ and $\Delta$ of $R$ are absorbing and all other states are transient (Section 4). The switch from transient to null and positive recurrent at $u = s$, for $\nu_0 = 0$, is that of the line-counting process of the pruned lookdown ASG (Section 5, Proposition 11), another process.

See [the representative ancestral type via the pruned lookdown ASG](representative-ancestral-type-via-the-pruned-lookdown-asg.md).

## Sources

- Ellen Baake, Fernando Cordero and Sebastian Hummel, "A probabilistic view on the deterministic mutation–selection equation: dynamics, equilibria, and ancestry via individual lines of descent", *J. Math. Biol.* 77(3) (2018), 795–820. <https://doi.org/10.1007/s00285-018-1228-8>
- Preprint version (the locators in this item follow its numbering): Ellen Baake, Fernando Cordero and Sebastian Hummel, "A probabilistic view on the deterministic mutation–selection equation: dynamics, equilibria, and ancestry via individual lines of descent", arXiv:1710.04573v2 (2018), Section 2 (Eq. for the deterministic limit and stable equilibrium), Section 4 (Definition 1 and the paragraph after it, Theorem 2, Corollary 4, Lemma 5, Corollary 6, Proposition 7 and the discussion after it), Section 5 (Proposition 11), <https://doi.org/10.48550/arXiv.1710.04573>.
