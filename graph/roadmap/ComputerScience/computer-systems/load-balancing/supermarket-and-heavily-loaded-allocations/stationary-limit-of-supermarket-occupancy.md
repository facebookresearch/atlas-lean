# Stationary limit of supermarket occupancy

Fix $0<\lambda<1$ and an integer $d\ge2$. In the supermarket model with
$n\ge1$ queues and all servers available to every arrival, the Markov process
of queue lengths is ergodic with a unique stationary law. Let $\mu_n$ be the
law of the occupancy profile when the queue lengths have this distribution.

As $n\to\infty$, the measures $\mu_n$ converge weakly on $Y$ with its
$\ell^1$ metric to the point mass at the mean-field equilibrium $\pi$:

$$
\mu_n\Rightarrow\delta_\pi,\qquad
\pi_i=\lambda^{(d^i-1)/(d-1)},\quad i\ge1.
$$

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Summable occupancy profiles for the supermarket model](summable-supermarket-occupancy-profiles.md)
- [Doubly exponential equilibrium tail of the supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Probability measures on a Polish space form a Polish space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md): the definition of the weak topology on laws.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Finite-horizon fluid limit of supermarket occupancy](finite-horizon-supermarket-fluid-limit.md)
- [Exponential decay towards the supermarket fixed point](exponential-decay-towards-the-supermarket-fixed-point.md): the stability argument needs weights compatible with the stationary tail bound.
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Expansion

- Establish recurrence and show that the stationary profiles form a
  [Tight family of probability measures](../../../../Probability/convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)
  in the weighted space of Rutten and Mukherjee, Theorem 5.
- Match that space to the weights in their Theorem 6, whose successive ratios
  are eventually a constant $r$ with $1<r<2/(1+\lambda)$.
- Justify the finite-horizon limit for converging random stationary starts,
  show that each subsequential limit is invariant under the deterministic
  evolution, and use attraction to identify it, as in §4.4.

## Sources

- D. Rutten and D. Mukherjee, [*Load Balancing Under Strict Compatibility Constraints*](https://www.debankur-mukherjee.com/publication/rm20), *Mathematics of Operations Research*, Articles in Advance (2022), §§1.2 and 2, pp. 2, 5–6 (fully flexible model), §3.1, Definitions 1–2 and Theorem 1, (4), pp. 6–8 (stationary limit), and §§4.2–4.4, Theorems 5–6 and (33)–(34), pp. 13–15 (recurrence, tightness, stability and interchange of limits).
- M. Mitzenmacher, [*The Power of Two Choices in Randomized Load Balancing*](https://www.eecs.harvard.edu/~michaelm/postscripts/tpds2001.pdf), *IEEE Transactions on Parallel and Distributed Systems* 12(10) (2001), §3.1, p. 1100 (concentration in equilibrium), citing N. D. Vvedenskaya, R. L. Dobrushin and F. I. Karpelevich, *Queueing System with Selection of the Shortest of Two Queues: An Asymptotic Approach*, *Problems of Information Transmission* 32(1) (1996), pp. 15–27 (not read; unverified).
