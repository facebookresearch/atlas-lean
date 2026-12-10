# Virus invasion probability under host dormancy

A lytic virus enters a large host population, and active hosts can turn dormant on contact with a virion. This page answers the question of how likely it is that a single virion starts a macroscopic epidemic when the carrying capacity is large.

**Model.** A stochastic individual-based model with carrying-capacity parameter $K > 0$ tracks the numbers of active hosts (type 1a), dormant hosts (type 1d), infected hosts (type 1i) and free virions (type 2):

- active hosts divide at rate $\lambda_1$ and die at rate $\mu_1 + C(n_{1a} + n_{1d} + n_{1i})/K$, where $n_{1a}, n_{1d}, n_{1i}$ are the current numbers of active, dormant and infected hosts, and $0 < \mu_1 < \lambda_1$ (logistic competition of strength $C$);
- virions decay at rate $\mu_2$;
- each active-host–virion pair meets at rate $D/K$: with probability $q$ the host senses the virion and becomes **dormant** (the virion survives), otherwise it becomes infected and the virion is absorbed;
- infected hosts recover to active at rate $r$ or lyse at rate $v$, releasing $m$ virions;
- dormant hosts resuscitate at rate $\sigma$ and die at rate $\kappa\mu_1$, $\kappa \ge 0$.

The parameters satisfy $q \in (0,1)$, $m \in \mathbb N$ with $m \ge 1$, and $C, D, r, v, \sigma, \mu_2 > 0$. In particular $r + v > 0$ and $(1-q)D\bar n_{1a} > 0$, which the formulas below and the irreducibility of $J_2$ use.

Without virus the host settles at the rescaled density $\bar n_{1a} = (\lambda_1 - \mu_1)/C$.

**Approximating branching process.** Freezing the active host density at $\bar n_{1a}$ gives a linear branching process $(\widehat N_{1d}, \widehat N_{1i}, \widehat N_2)$ on $\mathbb N_0^3$ with transitions $(x,y,z) \to (x+1,y,z)$ at rate $qD\bar n_{1a}z$; $(x-1,y,z)$ at rate $(\kappa\mu_1+\sigma)x$; $(x,y+1,z-1)$ at rate $(1-q)D\bar n_{1a}z$; $(x,y-1,z)$ at rate $ry$; $(x,y-1,z+m)$ at rate $vy$; and $(x,y,z-1)$ at rate $\mu_2z$. Its $(1i,2)$ projection is itself a branching process, with irreducible mean matrix

$$J_2 = \begin{pmatrix} -(r+v) & mv \\ (1-q)D\bar n_{1a} & -((1-q)D\bar n_{1a}+\mu_2)\end{pmatrix},$$

whose eigenvalues are real. Its largest eigenvalue, the Malthusian rate, is

$$\tilde\lambda = \frac{-\big(r+v+(1-q)D\bar n_{1a}+\mu_2\big) + \sqrt{\big(r+v+(1-q)D\bar n_{1a}+\mu_2\big)^2 - 4\big((r+v-mv)(1-q)D\bar n_{1a} + (r+v)\mu_2\big)}}{2}.$$

**Extinction probability.** Starting from $(0,0,1)$, the process $(\widehat N_{1d}, \widehat N_{1i}, \widehat N_2)$ goes extinct with probability $s_2$, the smallest nonnegative root of

$$(1-q)D\bar n_{1a}\frac{v}{r+v}x^m - \big((1-q)D\bar n_{1a} + \mu_2\big)x + \mu_2 + (1-q)D\bar n_{1a}\frac{r}{r+v} = 0.$$

**Notation.** Let $\mathbf N^K_t = (N^K_{1a,t}, N^K_{1d,t}, N^K_{1i,t}, N^K_{2,t})$ be the numbers of active, dormant and infected hosts and of virions at time $t$, each divided by $K$. We also write $N^K_\upsilon(t)$ for $N^K_{\upsilon,t}$. For $\beta > 0$ let

$$S_\beta = \Big\{\tilde n \in (0,\infty)^4 : \tilde n_\upsilon \ge \beta \ \text{for } \upsilon \in \{1a,1d,1i,2\},\ \tilde n_{1a}+\tilde n_{1d}+\tilde n_{1i} \le \bar n_{1a}-\beta,\ \tilde n_2 \le \frac{mv\bar n_{1a}}{\mu_2}-\beta\Big\}$$

be the persistence set, $T_{S_\beta} = \inf\{t \ge 0 : \mathbf N^K_t \in S_\beta\}$ its hitting time, and $T^2_0 = \inf\{t \ge 0 : N^K_{1i,t} + N^K_{2,t} = 0\}$ the extinction time of the epidemic (no infected hosts and no virions).

**Theorem.** Suppose $\tilde\lambda \ne 0$, $N^K_{1a}(0) \to \bar n_{1a}$ almost surely as $K \to \infty$, and $(N^K_{1d}(0), N^K_{1i}(0), N^K_2(0)) = (0, 0, 1/K)$ (a single virion). Then for all small $\beta > 0$, $\displaystyle\lim_{K\to\infty}\mathbb{P}\big(T_{S_\beta} < T^2_0\big) = 1 - s_2$.

## Expansion

While the virus is rare, the active host density stays near $\bar n_{1a}$, and the virus-related types (1d, 1i, 2) form an approximately linear multitype branching process. A virion is absorbed into an infection at rate $(1-q)D\bar n_{1a}$, and an infection yields $m$ virions with probability $v/(r+v)$. First-step analysis gives the polynomial for $s_2$. Dormant cells play no role in supercriticality because they neither infect nor produce virions. They only reduce the fraction of encounters that convert into infections.

## Sources

- Jochen Blath and András Tóbiás, "Microbial virus epidemics in the presence of contact-mediated host dormancy", ESAIM: Probability and Statistics 27 (2023), 174–220, <https://doi.org/10.1051/ps/2022022>; numbering as in arXiv:2107.11242v3: Theorem 2.8 (Section 2.4).
