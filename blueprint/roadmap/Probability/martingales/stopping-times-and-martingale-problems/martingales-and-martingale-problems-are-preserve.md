# Martingales and martingale problems are preserved by the usual augmentation

Let $(\Omega,\mathcal A,P)$ be a probability space, $T>0$ and $(\mathcal F_t)_{t\in[0,T]}$ a [filtration](filtrations-and-stopping-times.md). Let $\mathcal N$ be the $P$-null sets, the subsets of sets $A\in\mathcal A$ with $P(A)=0$, and let $\mathcal F^P_t=\sigma(\mathcal F_t\cup\mathcal N)$. The usual augmentation is

$$\mathcal F^{\mathrm{aug}}_t=\bigcap_{u\in(t,T]}\mathcal F^P_u\quad(t<T),\qquad\mathcal F^{\mathrm{aug}}_T=\mathcal F^P_T,$$

so no right limit is taken at the terminal time. Then:

1. Every $(\mathcal F_t)$-martingale $(M_t)_{t\in[0,T]}$ with right-continuous paths is an $(\mathcal F^{\mathrm{aug}}_t)$-martingale. Completion changes no conditional expectation, and for $s<t\le T$, $\mathbb E[M_t\mid\mathcal F^{\mathrm{aug}}_s]=\lim_n\mathbb E[M_t\mid\mathcal F^P_{s+1/n}]=\lim_nM_{s+1/n}=M_s$ by backward martingale convergence in $L^1$ and right-continuity.
2. Consequently, if a process $X$ with continuous paths solves the [martingale problem](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md) for $(A,\mu)$ with respect to $(\mathcal F_t)$ on $[0,T]$, and every pair $(f,Af)$ used is bounded and continuous, then $X$ solves the same martingale problem with respect to $(\mathcal F^{\mathrm{aug}}_t)$.
3. For a continuous $(\mathcal F_t)$-adapted process with values in a metric space, hitting times of closed sets are $(\mathcal F_t)$-stopping times and hence $(\mathcal F^{\mathrm{aug}}_t)$-stopping times, and hitting times of open sets are $(\mathcal F^{\mathrm{aug}}_t)$-stopping times, by [usual conditions and continuous-time hitting times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/usual-conditions-and-continuous-time-hitting-tim.md), since $(\mathcal F^{\mathrm{aug}}_t)$ is complete and right-continuous.

## Depends on

- [Filtrations and stopping times](filtrations-and-stopping-times.md)
- [Martingale problems (generic definition)](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Usual conditions and continuous-time hitting times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/usual-conditions-and-continuous-time-hitting-tim.md)

## Proof depends on

- [General optional stopping for uniformly integrable martingales](../optional-stopping-theorem/integral-stopped-value-at-top-eq-of-unif.md)

## Expansion

**Completion and the decreasing fields.** Work in the completed ambient probability space when adjoining subsets of ambient null sets. Every event in $\sigma(\mathcal G\cup\mathcal N)$ agrees almost surely with an event in $\mathcal G$: the events having such a representative form a sigma-field containing $\mathcal G$ and $\mathcal N$. For integrable $Y$, the original conditional expectation therefore satisfies the defining integral identities on the enlarged field too.

For fixed $0\le s<t\le T$, put $u_n=s+(t-s)/(n+1)$ for $n\ge1$ and $\mathcal G_n=\mathcal F^P_{u_n}$. These times lie strictly between $s$ and $t$ and decrease to $s$. They are cofinal from above: for every $u\in(s,T]$ some $u_n\le u$. Thus $\bigcap_n\mathcal G_n=\mathcal F_s^{\mathrm{aug}}$. This choice keeps all evaluations inside the time interval; the sequence $s+1/n$ in the statement can likewise be read on its eventually in-range tail with $s+1/n<t$.

**Preservation of the martingale identity.** By completion and the raw martingale identity, $\mathbb E[M_t\mid\mathcal G_n]=M_{u_n}$ almost surely for each $n$. The reverse martingale theorem applies to the single integrable variable $M_t$ and gives convergence to $\mathbb E[M_t\mid\mathcal F_s^{\mathrm{aug}}]$ almost surely and in $L^1$. On the common full-probability event for these countably many identities, right-continuity of the paths identifies the almost-sure limit as $M_s$. Adaptedness follows from the inclusion of the original fields, and integrability is unchanged. To check right-continuity of the augmented filtration at $s<T$, use the same cofinality: for every $u>s$ choose an intermediate $r$ with $s<r<u\le T$, so $\mathcal F_r^{\mathrm{aug}}\subseteq\mathcal F_u^P$. The opposite inclusion for the intersection over $r>s$ follows from monotonicity of the augmented filtration. At $T$ there is only the completed terminal field, with no later field.

**Martingale problem and hitting times.** For each of the existing bounded continuous test pairs, continuity of $f$ and of the paths of $X$ gives continuity of $f(X_t)$; boundedness of $Af$ gives a continuous time integral, and boundedness on the fixed horizon gives integrability of the test martingale. Apply the same martingale argument to each test, without changing the domain. For hitting times retain the continuous-path argument in the linked prerequisite. For an open set, pass from the strict hit-before events to the stopping-time event at $s<T$ using times decreasing to $s$ within $[0,T]$. At $T$ the event of a hit by $T$ is measurable in the terminal field by testing on a countable dense set of times together with $T$. Closed-set hits use the original continuous-path argument.

The proof should also check:

- without right-continuity of $M$ the identity $\mathbb E[M_t\mid\mathcal F_{s+}]=M_s$ can fail; for example, let $M_0=0$ in the trivial field and reveal a centered random sign $Y$ at every $t>0$, with $M_t=Y$. This is a martingale in the raw filtration, but $\mathcal F_0^{\mathrm{aug}}$ already contains $Y$, so $\mathbb E[M_t\mid\mathcal F_0^{\mathrm{aug}}]=Y\ne M_0$;
- a non-dyadic horizon such as $T=1/3$, where $\mathcal F^{\mathrm{aug}}_T=\mathcal F^P_T$ and right limits are taken only at $t<1/3$;
- for a filtration that jumps exactly at $T$, $\mathcal F^{\mathrm{aug}}_T$ is the completed $\mathcal F_T$, with no intersection over $u>T$.

## Sources

- Rick Durrett, [*Probability: Theory and Examples*](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), Version 5, January 11, 2019, §4.7, Theorem 4.7.3 (printed p. 250), for almost-sure and $L^1$ convergence of conditional expectations along decreasing sigma-fields. The fixed-horizon argument above applies this result to the completed fields.
- Davar Khoshnevisan, [*Continuous-Parameter Martingales*](https://www.math.utah.edu/~davar/math7880/S11/Chapters/Ch3.pdf), University of Utah lecture notes, Chapter 3, pp. 15–16, Definition 2 and the construction following it, for the usual conditions and augmentation on the half-line. This is background for the construction, not the fixed-horizon argument.

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren 293, Springer, 1999, <https://link.springer.com/book/10.1007/978-3-662-06400-9>, augmentation and martingales (topic).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, usual augmentation of filtrations (Ch. 1, topic).
