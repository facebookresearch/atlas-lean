# Jump–hold paths of a stochastic reaction network solve the random time-change equations

Let $C$ be a [stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/stochastic-crn.md)
with a finite set $S$ of species and a finite set $\rho$ of reactions, with propensities $\lambda_r$, let
$x_0 \in \mathbb{N}^S$, and suppose that the [path](../non-explosion-of-stochastic-reaction-networks/path-2.md)
$X$ of its jump–hold chain started at $x_0$, built from the step sequence under the
[law of the steps](../non-explosion-of-stochastic-reaction-networks/input-measure-2.md), does not explode: its
[jump times](../non-explosion-of-stochastic-reaction-networks/jump-time-2.md) tend to $\infty$ almost surely.
This node records the obligation to show that, on an enlargement of the underlying probability space, there are
independent unit-rate
[Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md) $Y_r$,
$r \in \rho$, such that almost every path of $X$ satisfies the
[random time-change equations](../kurtz-s-law-of-large-numbers-for-reaction-networ/is-chain-path.md) of $C$
driven by the paths of the $Y_r$. Jump–hold simulators of such networks then fall under
[Kurtz's law of large numbers](../kurtz-s-law-of-large-numbers-for-reaction-networ/tendsto-measure-deviation.md),
which assumes only unit-rate Poisson drivers, not their independence. Naming a continuous-time Markov chain is
not this construction.

## Depends on

- [Path of a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/path-2.md)
- [Random time-change equations of a stochastic reaction network](../kurtz-s-law-of-large-numbers-for-reaction-networ/is-chain-path.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Jump kernel of a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/jump-pmf.md)
- [Each clock of the step sequence has the rate-one exponential law](../non-explosion-of-stochastic-reaction-networks/input-measure-map-clock.md)

## Expansion

A good expansion proves the representation in three steps and gives each its own page.

1. Write the path in the form (2.10) of Anderson and Kurtz (2011): one unit-rate Poisson clock run at the total
   propensity $\lambda(X(t))$, and independent uniform marks that choose reaction $r$ with probability
   $\lambda_r(X(t-))/\lambda(X(t-))$ at each jump. The [jump kernel](../non-explosion-of-stochastic-reaction-networks/jump-pmf.md)
   records only the next state, so a jump that several reactions can produce is split among them by the marks,
   on an enlarged space. Thinning (§2.4, (2.8)–(2.9)) then shows that the counting processes $R_r$ of the
   reactions have no common jumps and intensities $\lambda_r(X(t))$, and $X(t) = x_0 + \sum_r R_r(t)\, \zeta_r$.
2. Counting processes without common jumps and with these intensities are time changes of independent unit-rate
   Poisson processes, perhaps on an enlarged sample space (§2.3, Lemma 1.4, which credits Meyer and Kurtz; for
   Markov chains, §2.5, Definition 1.6 and Lemma 1.7). This gives the equations up to each jump time $\tau_k$.
   For the law of large numbers alone, equality in law is enough, since its conclusion depends only on the law of
   the path; the source states that the system (2.8)–(2.9) has the same distribution as the solution of the
   time-change equations (§2.4).
3. Non-explosion, for instance from the
   [drift criterion](../non-explosion-of-stochastic-reaction-networks/ae-tendsto-jump-time-at-top-2.md), makes
   the representation hold for all $t \ge 0$.

The law of the simulated path itself is recorded on
[the exactness of the SSA path law](../../../Biology/systems-biology/stochastic-biochemical-dynamics/exactness-of-the-ssa-path-law.md).
Open reactors, fluctuations and long-time limits have their own pages in this folder and in the related topics of
the folder page.

## Sources

- D. F. Anderson and T. G. Kurtz, *Continuous time Markov chain models for chemical reaction networks*, in
  H. Koeppl, G. Setti, M. di Bernardo and D. Densmore (eds.), *Design and Analysis of Biomolecular Circuits*,
  Springer, New York (2011), pp. 3–42, <https://doi.org/10.1007/978-1-4419-6766-4_1>, authors' copy:
  <https://people.math.wisc.edu/~dfanderson/papers/SURVEY_AndKurtz.pdf>, §2.2, equation (2.6) and its
  jump-by-jump solution up to explosion; §2.3, Lemma 1.4; §2.4, the thinning construction (2.8)–(2.10) and
  its equality in distribution with the time-change solution; §2.5, Definition 1.6 and Lemma 1.7; §2.6, the
  next-reaction and direct methods as simulations of (2.6) and (2.10).
- T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov processes*,
  *Journal of Applied Probability* 7 (1970) 49–58 (not read; unverified): the law of large numbers for pure jump
  Markov processes.
