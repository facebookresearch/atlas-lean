# Lifting a jump–hold path to independent Poisson clocks

Let $C$ be a stochastic chemical reaction network with finite species set $S$, finite reaction set $\rho$, propensities $\lambda_r$ and reaction vectors $\zeta_r$. Let $X$ be its jump–hold path from $x_0\in\mathbb N^S$ under the law of the steps, with $X(t)=x_0$ for $t<0$. Assume that the jump times tend to infinity almost surely.

The target is to construct, on an extension of this probability space, independent unit-rate Poisson processes $(Y_r)_{r\in\rho}$ for which almost every path of the given $X$ satisfies the random time-change equations. In particular, the desired identity is

$$
X(t)=x_0+\sum_{r\in\rho}\zeta_r Y_r\!\left(\int_0^t\lambda_r(X(s))\,ds\right)\qquad(t\ge 0).
$$

The extension must retain the original path, not merely produce a path with the same law. With no reactions the family is empty and the sum is zero.

## Depends on

- [Stochastic chemical reaction network](../non-explosion-of-stochastic-reaction-networks/stochastic-crn.md)
- [Path of a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/path-2.md)
- [Law of the steps driving a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/input-measure-2.md)
- [Jump times of a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/jump-time-2.md)
- [Reaction vector of a reaction](../kurtz-s-law-of-large-numbers-for-reaction-networ/reaction-vector.md)
- [Internal clock of a reaction along a count path](../kurtz-s-law-of-large-numbers-for-reaction-networ/clock.md)
- [Random time-change equations of a stochastic reaction network](../kurtz-s-law-of-large-numbers-for-reaction-networ/is-chain-path.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Product σ-algebra of a family of measurable spaces](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Jump kernel of a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/jump-pmf.md)
- [Law of the next reaction at a state with nonzero total propensity](../non-explosion-of-stochastic-reaction-networks/reaction-pmf.md)
- [Each clock of the step sequence has the rate-one exponential law](../non-explosion-of-stochastic-reaction-networks/input-measure-map-clock.md)
- [Total propensity of a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/total-rate.md)
- [Holding rate, with a fictitious rate one at absorbing states](../non-explosion-of-stochastic-reaction-networks/hold-rate.md)
- [Intensity in a finite system of counting processes](../../../Probability/point-processes/palm-calculus-and-point-processes/intensity-in-a-finite-system-of-counting-processes.md)
- [Independent Poisson clocks for counting processes without common jumps](../../../Probability/point-processes/palm-calculus-and-point-processes/independent-poisson-clocks-for-counting-processes-without-common-jumps.md)

## Expansion

- A reaction labelling of the given jump–hold path that preserves the step law.
- The intensities of the labelled counts and the absence of simultaneous jumps.
- Extension of the random time-change identities to all finite times under non-explosion.

## Related topics

- [Drift criterion for non-explosion of a stochastic reaction network](../non-explosion-of-stochastic-reaction-networks/ae-tendsto-jump-time-at-top-2.md): a sufficient condition for the hypothesis on jump times.
- [Exactness of the SSA path law](../../../Biology/systems-biology/stochastic-biochemical-dynamics/exactness-of-the-ssa-path-law.md): equality of state-path laws for the direct method.
- [Kurtz's law of large numbers for density-dependent reaction networks](../kurtz-s-law-of-large-numbers-for-reaction-networ/tendsto-measure-deviation.md): the application to the large-volume limit uses the time-change equations with unit-rate drivers and does not require their mutual independence.

## Sources

- D. F. Anderson and T. G. Kurtz, [*Continuous time Markov chain models for chemical reaction networks*](https://people.math.wisc.edu/~dfanderson/papers/SURVEY_AndKurtz.pdf), authors’ copy, Chapter 1, §2.2, (2.6) and the discussion of explosion; §2.3, Lemma 1.4; §2.4, (2.8)–(2.10) and the comparison in distribution following (2.9); §2.5, Definition 1.6 and Lemma 1.7; §2.6, opening discussion of the two simulation methods. The conditional labelling of the given step sequence is the task here.
- D. F. Anderson and T. G. Kurtz, *Continuous time Markov chain models for chemical reaction networks*, in H. Koeppl, G. Setti, M. di Bernardo and D. Densmore (eds.), *Design and Analysis of Biomolecular Circuits*, Springer, New York (2011), pp. 3–42, <https://doi.org/10.1007/978-1-4419-6766-4_1> (not read; unverified).
- T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov processes*, *Journal of Applied Probability* 7 (1970), pp. 49–58, on the law of large numbers for pure jump Markov processes (not read; unverified).
