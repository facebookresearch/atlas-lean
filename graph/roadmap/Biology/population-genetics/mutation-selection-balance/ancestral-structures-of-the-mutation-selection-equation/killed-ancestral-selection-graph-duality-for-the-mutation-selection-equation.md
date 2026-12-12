# Killed ancestral selection graph duality for the mutation–selection equation

**Setting.** Let $s \ge 0$, $u > 0$ and $\nu_0 \in [0, 1]$, with $\nu_1 = 1 - \nu_0$. In the two-type haploid Moran model of size $N$, type-0 (fit) individuals reproduce at rate $1+s$ and type-1 (unfit) individuals at rate $1$, the offspring replacing an individual chosen uniformly; every individual mutates at rate $u$ to type $i$ with probability $\nu_i$. Let $y$ solve the **mutation–selection equation**

$$\frac{dy}{dt} = -s\,y(1-y) - u\nu_0\,y + u\nu_1(1-y)$$

on $[0, \infty)$. Without rescaling parameters or time, if the scaled initial counts of the two types converge in probability to $(1 - y(0), y(0))$, then the type-1 frequency converges as $N \to \infty$ to $y$, uniformly on compacts in probability. The right-hand side is the Riccati field $s y^2 - (s+u)y + u\nu_1$, and

$$\bar y = \frac12\Big(1 + \frac{u}{s} - \sqrt{\Big(1-\frac{u}{s}\Big)^2 + 4\nu_0\frac{u}{s}}\Big) \ (s > 0), \qquad \bar y = \nu_1 \ (s = 0)$$

is an equilibrium in $[0, 1]$. It is Lyapunov stable for the solutions started in $[0,1]$ and attracts those that start near it, and it is the only equilibrium in $[0,1]$ that is Lyapunov stable for these solutions.

**Killed ASG.** Starting from $n$ lines, each line independently branches at rate $s$, is pruned (removed) at rate $u\nu_1$, and at rate $u\nu_0$ per line (total rate $R\,u\nu_0$ when there are $R$ lines) the whole process is sent to a cemetery state $\Delta$. Let $R_r \in \mathbb{N}_0 \cup \{\Delta\}$ be its line count, with the convention $y_0^{\Delta} = 0$. Its laws $P(R_r = m \mid R_0 = n)$, $m \in \mathbb N_0$, are the solutions of the forward equations of this chain, which exist and are unique for every $n$; the cemetery carries the remaining mass.

**Theorem (duality).** For all $n$, every solution $y$ with $y(0) = y_0 \in [0,1]$, and $t \ge 0$,

$$y(t)^n = E\big[y_0^{R_t} \mid R_0 = n\big].$$

Consequently $E[\bar y^{R_r} \mid R_0 = n] = \bar y^n$ for every $r \ge 0$, and the probability of absorption in $0$ is a power of the equilibrium:

$$P(R_r = 0 \mid R_0 = n) \to \bar y^{\,n} \qquad (r \to \infty).$$

**Absorption (error threshold).** For $n \ge 1$ lines:

1. If $\nu_0 = 1$, then $\bar y = 0$ and $P(R_r \ne \Delta) \to 0$: $R$ is absorbed in $\Delta$ almost surely.
2. If $\nu_0 \in (0,1)$, then $P(R_r \notin \{0, \Delta\}) \to 0$: $R$ is absorbed in $\{0, \Delta\}$ almost surely.
3. If $\nu_0 = 0$ and $u < s$, then $\bar y = u/s < 1$, $P(R_r = 0) \to (u/s)^n < 1$, $P(R_r = \Delta) = 0$ for every $r$, and $P(1 \le R_r \le K) \to 0$ for every $K$: $R$ is absorbed in $0$ with probability $(u/s)^n < 1$, and the rest of its mass leaves every finite set (the fit type persists).
4. If $\nu_0 = 0$ and $u \ge s$, then $\bar y = 1$ and $P(R_r = 0) \to 1$: $R$ is absorbed in $0$ almost surely (the fit type is lost).

The transition at $u = s$ for unidirectional mutation is the error threshold, seen genealogically as the line count switching from survival with positive probability to almost sure absorption in $0$.

## Remarks

The source's claims beyond the statement above.

- From the identity $E[\bar y^{R_r} \mid R_0 = n] = \bar y^n$ the source concludes that "$(\bar y^{R_r})_{r \ge 0}$ is a martingale" (arXiv:1710.04573v2, Section 4, Corollary 4, p. 10).
- It writes the equilibrium as an absorption probability, "$\bar y = P(\lim_{r\to\infty} R_r = 0 \mid R_0 = 1)$" (Corollary 6, Eq. (4.6), p. 10).
- In case 3 it states that "conditional on non-absorption of R in 0, $R_r \to \infty$ with probability 1" (Lemma 5 (iii), p. 10).
- "The states 0 and $\Delta$ are absorbing; all other states are transient." (Section 4, after Eq. (4.1), p. 8). The switch from transient to null and positive recurrent at $u = s$, for $\nu_0 = 0$, is that of the line-counting process of the pruned lookdown ASG (Section 5, Proposition 11), another process; see [the representative ancestral type via the pruned lookdown ASG](representative-ancestral-type-via-the-pruned-lookdown-asg.md).

## Expansion

Read forward, a sampled individual is unfit at time $t$ exactly when all its potential ancestors in the graph are unfit at time $0$ and no beneficial mutation hits them: branching at rate $s$ adds the incoming parent of a selective event (the individual is unfit only if both potential parents are), a deleterious mutation decides the type of a line regardless of its past (prune), and a beneficial mutation decides it is fit (kill). Hence $P(\text{all } n \text{ sampled unfit}) = y(t)^n = E[y_0^{R_t}]$. Differentiating the right side gives the generator identity $\partial_t E[y_0^{R_t}] = (s y_0^2 - (s+u)y_0 + u\nu_1)\,\partial_{y_0}E[y_0^{R_t}]$, which is the ODE. At equilibrium, $\bar y^{R_r}$ is a bounded martingale that converges to $1$ on absorption in $0$ and to $0$ otherwise. Case 3 is a supercritical birth–death chain with birth rate $s$ and death rate $u$.

## Sources

- Ellen Baake, Fernando Cordero and Sebastian Hummel, "A probabilistic view on the deterministic mutation–selection equation: dynamics, equilibria, and ancestry via individual lines of descent", *J. Math. Biol.* 77(3) (2018), 795–820. <https://doi.org/10.1007/s00285-018-1228-8>
- Preprint version (the locators in this item follow its numbering): Ellen Baake, Fernando Cordero and Sebastian Hummel, "A probabilistic view on the deterministic mutation–selection equation: dynamics, equilibria, and ancestry via individual lines of descent", arXiv:1710.04573v2 (2018), Section 2 (Eq. for the deterministic limit and stable equilibrium), Section 4 (Definition 1 and the paragraph after it, Theorem 2, Corollary 4, Lemma 5, Corollary 6, Proposition 7 and the discussion after it), Section 5 (Proposition 11), <https://doi.org/10.48550/arXiv.1710.04573>.
