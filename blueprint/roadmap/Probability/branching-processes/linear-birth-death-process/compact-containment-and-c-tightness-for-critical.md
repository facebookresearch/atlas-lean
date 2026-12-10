# Compact containment and C-tightness for rescaled critical binary branching

Fix $\gamma>0$ and $x\ge0$. For $N\ge1$ let $Z^N$ be the [linear birth–death process](prob.md) in which each individual gives birth at rate $\gamma N/2$ and dies at rate $\gamma N/2$, started from $Z^N_0=\lfloor Nx\rfloor$, and put $M^N_t=Z^N_t/N$. Then:

1. $M^N$ is a martingale with jumps of size $1/N$ and predictable quadratic variation

$$\langle M^N\rangle_t=\gamma\int_0^tM^N_s\,ds,$$

obtained from [the predictable quadratic variation of Dynkin martingales](../../martingales/stopping-times-and-martingale-problems/predictable-quadratic-variation-of-dynkin-martin.md) for the chain stopped on leaving $\{Z\le KN\}$, followed by localization $K\to\infty$.

2. $\mathbb E(M^N_t)^2=(\lfloor Nx\rfloor/N)^2+\gamma(\lfloor Nx\rfloor/N)\,t$ exactly, and for every $T>0$, uniformly in $N$,

$$\mathbb E\sup_{t\le T}(M^N_t)^2\le4\,(x^2+\gamma xT).$$

3. For every $T>0$ there is $C=C(x,\gamma,T)$ such that for all $N$, all stopping times $\tau\le T$ and all $0<\delta\le1$,

$$\mathbb E\bigl|M^N_{\tau+\delta}-M^N_\tau\bigr|^2=\gamma\,\mathbb E\int_\tau^{\tau+\delta}M^N_s\,ds\le\gamma\,\delta\,\mathbb E\sup_{s\le T+1}M^N_s\le C\,\delta .$$

Consequently the laws of $(M^N)_{N\ge1}$ satisfy compact containment in $[0,\infty)$ and are C-tight in $D([0,T],[0,\infty))$, by the [Aldous tightness criterion with initial and compact-containment conditions](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md): the initial values are deterministic and converge, compact containment follows from item 2 and Markov's inequality, Aldous's condition from item 3, and the maximal jump is at most $1/N\to0$. Discrete-generation critical Galton–Watson processes with general offspring laws are a separate statement; they need third-moment or Lindeberg control of the jumps.

## Depends on

- [Kendall's law of the linear birth–death process](prob.md)
- [Predictable quadratic variation of Dynkin martingales for bounded-generator jump processes](../../martingales/stopping-times-and-martingale-problems/predictable-quadratic-variation-of-dynkin-martin.md)
- [Aldous tightness criterion in D([0,T],E) with initial and compact-containment conditions](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)

## Proof depends on

- [Non-explosion criteria and Kolmogorov equations (countable state)](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Doob's $L^2$ maximal inequality for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)

## Expansion

**Stop at a bounded population.** Fix $N$, write $M=M^N$ and $m_N=\lfloor Nx\rfloor/N$, and fix a finite horizon $H$. The linked linear birth–death example in the non-explosion criterion applies with $V(z)=z$ and zero drift at this fixed $N$. For an integer $K>x$, let $\tau_K$ be the first time $Z^N>KN$. Retain the overshoot state $KN+1$ as absorbing in the stopped chain, so that its state space is finite and its rates are bounded. Before the stop the jumps $\pm1/N$ each have rate $\gamma N^2M/2$: the drift of the coordinate is zero, and the generator applied to its square is $\gamma M$. Both generator values are zero in the absorbing overshoot state.

Apply the stopped Dynkin and bracket identities to the coordinate (or center it by $m_N$). The stopped $M$ and its square minus $A^K_t=\gamma\int_0^{t\wedge\tau_K}M_s\,ds$ are martingales. Thus $\mathbb E M_{t\wedge\tau_K}=m_N$ and

$$
\mathbb E[M_{t\wedge\tau_K}^2]
=m_N^2+\gamma\,\mathbb E\int_0^{t\wedge\tau_K}M_s\,ds
\le m_N^2+\gamma m_N t,
$$

using $\mathbf 1_{\{s<\tau_K\}}M_s\le M_{s\wedge\tau_K}$. This estimate does not use an unstopped moment identity.

**Remove the stop.** Doob's $L^2$ inequality on the stopped martingale bounds the expected squared supremum on $[0,H]$ by $4(m_N^2+\gamma m_N H)$. Non-explosion gives finitely many jumps on every bounded interval, so $\tau_K\to\infty$ almost surely. Fatou's lemma now gives the same bound for the unstopped squared supremum. That integrable bound on the square, and $\gamma H\sup_{s\le H} M_s$ for the integral, give domination on $[0,H]$. Pass to the limit in the two stopped martingale identities at deterministic times, testing against events in the earlier sigma-field. This proves that $M$ and $M^2-A$ are martingales, where $A_t=\gamma\int_0^t M_s\,ds$ is continuous, adapted and increasing, hence predictable. Taking expectations and using $\mathbb E M_s=m_N$ gives the exact second moment. Taking $H=T$ in the maximal bound and using $m_N\le x$ gives the uniform estimate.

**Separate containment from increment control.** For bounded stopping times $\tau\le\sigma\le H$, optional stopping for $M$ makes the cross term $\mathbb E[M_\tau(M_\sigma-M_\tau)]$ zero; the squared supremum bound ensures integrability. Optional stopping for $M^2-A$ then gives

$$
\mathbb E|M_\sigma-M_\tau|^2=\mathbb E(A_\sigma-A_\tau).
$$

Use $\sigma=\tau+\delta$ and $H=T+1$ for the increment identity as stated. For the Aldous condition on $[0,T]$, use $\sigma=(\tau+\delta)\wedge T$ in the same calculation: the bracket increment is bounded by $\gamma\delta\sup_{s\le T}M_s$, and Chebyshev's inequality gives the required convergence in probability. The squared maximal bound and Markov's inequality give compact containment on intervals $[0,R]$ uniformly in $N$. Finally every jump has absolute size at most $1/N$, giving the continuity of subsequential limits under the linked criterion, without identifying a limit law.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, branching limits and compact containment (topic).
