# Doob's $L^2$ maximal inequality for right-continuous martingales

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $M=(M_t)_{t\ge0}$ a real martingale with right-continuous paths. If $T\ge0$ and $\mathbb E M_T^2<\infty$, then

$$\mathbb E\Bigl[\sup_{0\le t\le T}M_t^2\Bigr]\le4\,\mathbb E\bigl[M_T^2\bigr].$$

## Proof

If $T=0$, the supremum is $M_0^2$, so the bound follows from $0\le\mathbb E M_0^2$. Suppose $T>0$.
For every fixed $s\in[0,T]$, the martingale identity gives $M_s=\mathbb E[M_T\mid\mathcal F_s]$ almost surely.
Conditional Jensen for $x\mapsto x^2$ gives $M_s^2\le\mathbb E[M_T^2\mid\mathcal F_s]$ almost surely. The right-hand
side is integrable with expectation $\mathbb E M_T^2$. Thus $M_s\in L^2$ without any moment assumption after $T$.

Fix $n\ge0$ and put $N=2^n$. The grid $D_n=\{kT/N:0\le k\le N,\ k\in\mathbb N\}$ includes both endpoints. To index
its samples by $\mathbb N$, set $u_k=T\min(k,N)/N$, $X_k=M_{u_k}$ and $\mathcal G_k=\mathcal F_{u_k}$: after index
$N$ both the process and the filtration stay fixed. Since $u_i\le u_j$ for $i\le j$, the $\mathcal G_k$ form a
filtration, each $X_k$ is $\mathcal G_k$-measurable, and

$$\mathbb E[X_j\mid\mathcal G_i]=\mathbb E[M_{u_j}\mid\mathcal F_{u_i}]=M_{u_i}=X_i\quad\text{almost surely}.$$

This is a square-integrable discrete martingale. Applying the finite-horizon inequality at index $N$, where $X_N=M_T$,
gives the same bound at every level:

$$A_n=\max_{s\in D_n}|M_s|,\qquad \mathbb E[A_n^2]\le 4\,\mathbb E[M_T^2].$$

Each $A_n$ is $\mathcal F_T$-measurable as a finite maximum. Each grid point of index $k$ reappears with index $2k$
at the next level. Thus $D=\bigcup_n D_n$ is countable and $A_n$ increases to the $\mathcal F_T$-measurable limit
$A=\sup_{s\in D}|M_s|$ in $[0,\infty]$. To identify it, fix a path and $0\le t<T$. The first point of $D_n$ at or to the right of $t$ is

$$r_n(t)=\frac{T}{2^n}\left\lceil\frac{2^n t}{T}\right\rceil,\qquad 0\le r_n(t)-t<T/2^n.$$

Nesting gives $r_{n+1}(t)\le r_n(t)$, so $r_n(t)\downarrow t$; if $t$ lies on a grid it is sampled exactly from that
level onward. By right continuity, $|M_t|=\lim_n|M_{r_n(t)}|\le A$. At $t=T$ the same bound holds because $T\in D_n$,
not because there is a limit from the left. Conversely $D_n\subseteq[0,T]$, so $A=\sup_{0\le t\le T}|M_t|$ on every
right-continuous path. If right continuity is understood almost surely, $A$ gives a measurable version of this supremum.
Since $A_n\ge0$, their squares increase to $A^2=\sup_{0\le t\le T}M_t^2$ on those paths. Monotone convergence gives

$$\mathbb E[A^2]=\lim_{n\to\infty}\mathbb E[A_n^2]\le4\,\mathbb E[M_T^2].$$

The factor $4$ bounds an expectation, not each path. For example, reveal a fair coin at time $T>0$, with payoff $0$ or
$2$. Its conditional mean is $1$ before $T$ and the revealed payoff thereafter. On the zero-payoff outcome the squared
maximum is $1$ but $4M_T^2=0$; on the other outcome the maximum is attained only at $T$ within $[0,T]$.

## Depends on

- [Filtrations and adapted processes](filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Integrability of a convex loss of a conditional expectation](../../statistical-estimation/rao-blackwell-theorem/integrable-comp-cond-exp.md), with loss $x\mapsto x^2$ and input $M_T$.
- [Rao–Blackwell inequality for one law](../../statistical-estimation/rao-blackwell-theorem/integral-comp-cond-exp-le.md), the expectation form of the same conditional Jensen bound.
- [Discrete-time martingales](../martingales-submartingales-and-supermartingales/martingale.md), for the sampled process.
- [Doob's L² maximal inequality, finite horizon](../doob-s-maximal-inequalities/doob-sq-maximal-ineq.md), at the last grid index.
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), for the measurable increasing sequence of squared maxima.

## Expansion

Identify the precise result in the cited editions that supports the right-continuous inequality, distinguishing the
source's path and filtration assumptions from those needed in the dyadic proof above.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Chapter 1, Section 3.
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer, 2016, Chapter 3.
