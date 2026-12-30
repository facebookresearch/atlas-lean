# Exact expected tumor site frequency spectrum and the transition from 1/j² to 1/j

The model starts with one founder. Its [birth–death parameters](../../part-02/birth-death-params.md)
are the per-cell division rate $r_0$ and death rate $0\le d_0<r_0$. Write
$\lambda_0=r_0-d_0$ for [net growth](../../part-02/net-growth-rate.md),
$p_0=d_0/r_0$ for the [extinction probability](../../part-02/extinction-prob.md),
and $q_0=1-p_0$ for the [survival probability](../../part-02/survival-prob.md).
Under the [noise law](../../part-02/noise-law-2.md), the neutral, distinct
mutations acquired by each daughter have independent counts of law $\mu$
on $\mathbb N$. The [whole-tumor spectrum](../../part-02/site-frequency-spectrum.md)
$S_j(t)$ counts mutations carried by exactly $j$ cells; the
[skeleton spectrum](../../part-02/skeleton-site-frequency-spectrum.md)
$\tilde S_j(t)$ counts them among [cells with an infinite line of descent](../../part-02/is-skeleton.md).

## Three observation schemes

For the linked expectation statements, $\mu$ is a probability measure whose
nonnegative integral of the count is $\max(0,w/2)$, with $w\in\mathbb R$.
The expectations take values in the extended nonnegative reals, and each
real formula on the right is converted by taking its nonnegative part. In
the source's model $w\ge 0$ is the mean number of mutations per division.

- **Skeleton at a fixed time (Proposition 1(1), Eq. (12)).** For integers
  $N,j\ge1$, at the [skeleton observation time](../../part-02/skeleton-fixed-time.md)
  $\tilde t_N=\log N/\lambda_0$, the [expected skeleton spectrum](../../part-02/lintegral-skeleton-site-frequency-spectr.md)
  conditional on [nonextinction](../../part-02/survival-event.md) is
  $(w/q_0)N$ times the [skeleton integral](../../part-02/skeleton-spectrum-integral.md).
  The [closed form](../../part-02/skeleton-spectrum-integral-eq.md) evaluates
  that integral for every natural $N$ and $j\ge1$.
- **Whole tumor at a fixed time (Proposition 2(1), Eq. (20)).** For integers
  $N,j\ge1$, at the [whole-tumor observation time](../../part-02/fixed-time.md)
  $t_N=\log(q_0N+p_0)/\lambda_0$, the [expected whole-tumor spectrum](../../part-02/lintegral-site-frequency-spectrum-fixed.md)
  conditional on [survival to $t_N$](../../part-02/survives.md) is $wN$ times
  the [fixed-time integral](../../part-02/total-spectrum-integral.md) at $p_0$.
- **Whole tumor at a fixed size (Proposition 2(2), Eq. (22)).** For integers
  $N\ge2$ and $1\le j\le N$, the [expected fixed-size spectrum](../../part-02/lintegral-site-frequency-spectrum-hittin.md)
  at the [first hitting time](../../part-02/hitting-time.md) $\tau_N$ of $N$
  cells is $(w/q_0)$ times the [fixed-size spectrum sum](../../part-02/fixed-size-spectrum.md)
  at $p_0$, conditional on [reaching size $N$](../../part-02/reaches-size.md).
  The sum uses the [solution](../../part-02/absorption-prob.md) of the
  [harmonic system and its boundary conditions](../../part-02/is-fixed-size-harmonic.md),
  [unique on the finite state space](../../part-02/eq-absorption-prob.md)
  [$S_N$](../../part-02/fixed-size-states.md) for $p\ge0$, with
  [absorbing targets](../../part-02/absorbing-targets.md) including $(j,N-j)$.
  The [pure-birth evaluation](../../part-02/fixed-size-spectrum-zero.md)
  gives $N/[j(j+1)]$ for the sum when $p=0$ and $1\le j\le N-1$.

## The two power-law limits

Write $C(p,j)$ for the [birth–death spectrum series](../../../../driver-mutations-in-a-two-type-branching-process/bd-sfs-constant.md).
For fixed $0\le p<1$, integer $j\ge1$ and real $w$, the
[large-size equivalence](../../part-02/is-equivalent-total-spectrum.md)
compares the scaled fixed-time integral with $wN C(p,j)$ as the natural
number $N\to\infty$. The two next results concern this series term, not
simultaneous limits of the finite-size spectrum:

- [High-frequency limit](../../part-02/is-equivalent-bd-sfs-constant-at-top.md):
  for fixed $0\le p<1$ and real $w,N$, $wN C(p,j)$ is asymptotically equivalent
  to $wN/[(1-p)j(j+1)]$ as the natural number $j\to\infty$ (Eq. (24)).
- [Near-critical limit](../../part-02/is-equivalent-bd-sfs-constant-nhds-lt-on.md):
  for fixed integer $j\ge1$ and real $w,N$, $wN C(p,j)$ is asymptotically
  equivalent to $wN/j$ as $p\to1$ from below (Eq. (25)).

## Remarks

The source gives two stochastic interpretations beyond the results above.
Conditional on [nonextinction](../../part-02/survival-event.md), the number of
skeleton cells is a Yule process, that is, a pure-birth process, with birth rate
$\lambda_0$ per cell and mean $e^{\lambda_0t}$ at time $t$ (§3.1, before Eq. (6)).
For $p=p_0$ and a target $(r,N-r)$ with $0\le r\le N$, the value
$h^{(r,N-r)}_{(\ell,m)}$ of the harmonic system's solution at $(\ell,m)\in S_N$ is
the probability that a Markov chain on $S_N$ started at $(\ell,m)$ is absorbed at
$(r,N-r)$; its state counts the $\ell$ cells with a given mutation and the $m$ cells
without it (Appendix B, proof of Proposition 2(2)).

In the source's Figure 7, which has $p_0=0.99$ and $N=10^4$ or $10^5$, the
fixed-time spectrum of Eq. (20) departs from the $1/j^2$ law when $j$ is of order $N$;
the authors attribute this to the variation in tumor size at time $t_N$ (§4.2, final
paragraph). This describes plotted spectra for given $N$, not a limit in which $j$
and $N$ grow together.

## Sources

- E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving tumors: a transition between power laws reveals a signature of cell viability", *Theoretical Population Biology* 142 (2021), 67–90, <https://doi.org/10.1016/j.tpb.2021.09.004>. Locators follow the [accepted author manuscript, arXiv:2102.11959v2](https://arxiv.org/abs/2102.11959v2), §§2–4 and Appendices A, B and F.
