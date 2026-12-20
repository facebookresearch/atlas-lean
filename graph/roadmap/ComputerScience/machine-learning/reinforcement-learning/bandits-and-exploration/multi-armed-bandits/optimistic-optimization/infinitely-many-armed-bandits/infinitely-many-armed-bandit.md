# Infinitely many-armed bandit with a reservoir of arms

A reservoir is a probability law $\rho$ on the set of probability laws on $[0, 1]$. For a law $\nu$ on $[0, 1]$, write
$\mu(\nu)$ for its mean. The infinitely many-armed bandit with reservoir $\rho$ has arms $\nu_1, \nu_2, \dots$, drawn
independently from $\rho$, with means $\mu_k = \mu(\nu_k)$. Given the arms, each arm $k$ has a stack of rewards
$X_{k,1}, X_{k,2}, \dots$, independent with law $\nu_k$, the stacks of different arms being independent.

A strategy plays one arm at each time $t = 1, 2, \dots$. With $K_{t-1}$ the number of distinct arms played before time
$t$ ($K_0 = 0$), it plays an arm $k_t \in \{1, \dots, K_{t-1} + 1\}$: either an arm already played or the next new
arm. The choice is a measurable function of the earlier choices and rewards and of a random variable independent of the
arms and the rewards. The reward at time $t$ is the next unused entry of the stack of $k_t$.

The reservoir satisfies the mean-reward assumption with $\mu^* \in (0, 1]$ and $\beta > 0$ when
$\Pr(\mu_1 > \mu^* - \varepsilon) = \Theta(\varepsilon^\beta)$ as $\varepsilon \to 0$: there are $a, b, \varepsilon_0 > 0$
with

$$
a\, \varepsilon^\beta \le \Pr(\mu_1 > \mu^* - \varepsilon) \le b\, \varepsilon^\beta \qquad \text{for } 0 < \varepsilon \le \varepsilon_0.
$$

The regret of the first $n$ plays is then

$$
R_n = n \mu^* - \sum_{t=1}^n \mu_{k_t}.
$$

## Depends on

- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Independence of σ-fields, random variables and events](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Measurable function](../../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Related topics

- [Reward-stack model of a stochastic bandit](../../reward-stack-model-of-a-stochastic-bandit.md): the same model of the rewards, for finitely many arms with given laws.

## Remarks

The source's claims beyond the statement above. Wang, Audibert and Munos note that, under the mean-reward assumption, the number
of arms to draw before one has a mean within $\varepsilon$ of $\mu^*$ is of order $\varepsilon^{-\beta}$, up to a
possible logarithmic factor (p. 3 and its footnote 3). The source states this without proof. They deduce from it constants $c_1, c_2 > 0$ with
$c_1 \varepsilon^\beta \le \Pr(\mu_1 > \mu^* - \varepsilon) \le \Pr(\mu_1 \ge \mu^* - \varepsilon) \le c_2 \varepsilon^\beta$
for every $\varepsilon \in [0, \mu^*]$ (inequality (2) and footnote 4, p. 3). Their upper bounds also assume a function
$V$ with $\sigma^2 \le V(\mu^* - \mu)$ almost surely, for the variance $\sigma^2$ of a drawn arm, which always holds with
$V(u) = \mu^*(1 - \mu^* + u)$ (assumption (C), p. 3).

## Sources

- Y. Wang, J.-Y. Audibert and R. Munos, "Algorithms for infinitely many-armed bandits", in *Advances in Neural Information Processing Systems 21* (NeurIPS 2008); cited by the printed pages of the HAL version, which adds the appendices, <https://hal.science/hal-00830178>: Section 1, the regret (p. 2), and Section 2, assumptions (A) and (B) and the rewards of an arm (p. 3).
  - **The model.** The source says that drawing an arm amounts to drawing its law of rewards, and that the rewards of arm $k$ are i.i.d. (p. 3). Its proof of the lower bound takes the arms in the order a strategy first plays them, each with its sequence of rewards (Appendix A, p. 9). The page states that model, with the stacks independent given the arms and the strategy free to use randomness of its own.
  - **The assumption.** The page writes the source's $\Theta(\varepsilon^\beta)$ with explicit constants.
