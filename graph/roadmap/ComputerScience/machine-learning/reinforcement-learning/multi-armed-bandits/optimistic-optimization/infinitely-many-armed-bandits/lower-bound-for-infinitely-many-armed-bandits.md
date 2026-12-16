# Lower bound for infinitely many-armed bandits

Let $\rho$ be a reservoir that satisfies the mean-reward assumption of the
[infinitely many-armed bandit](infinitely-many-armed-bandit.md) with $\mu^* \in (0, 1]$ and $\beta > 0$, and let
$c_2 > 0$ be such that

$$
\Pr(\mu_1 \ge \mu^* - \varepsilon) \le c_2\, \varepsilon^\beta \qquad \text{for every } \varepsilon \in [0, \mu^*].
$$

Then there is a constant $c > 0$ that depends only on $c_2$ and $\beta$ such that every strategy has, for every
$n \ge 2$,

$$
\mathbb E[R_n] \ge c\, n^{\beta/(1+\beta)}.
$$

## Proof sketch

Fix $0 < \delta < \delta' < \mu^*$, take the first arm whose mean exceeds $\mu^* - \delta$, and let $\bar K$ be the
number of arms before it with mean at most $\mu^* - \delta'$. On every outcome, either no arm played has mean above
$\mu^* - \delta$ and the regret is at least $n\delta$, or the arms before that first arm have all been played and the
regret is at least $\bar K \delta'$. With $\kappa = n\delta/\delta'$ this gives
$\mathbb E[R_n] \ge \delta' \kappa \Pr(\bar K \ge \kappa)$. Since $\bar K$ depends only on the means of the arms, in
their order, $\bar K + 1$ is a geometric number of trials with parameter
$p = \Pr(\mu_1 > \mu^* - \delta) / \Pr(\mu_1 \notin (\mu^* - \delta', \mu^* - \delta])$. The source takes
$\delta' = (2c_2)^{-1/\beta}$ and $\delta = \delta' n^{-1/(1+\beta)}$, for which $\kappa = n^{\beta/(1+\beta)}$ and
$p \le 1/\kappa$ (Appendix A, p. 9).

## Depends on

- [Infinitely many-armed bandit with a reservoir of arms](infinitely-many-armed-bandit.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Geometric number of trials](../../../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)

## Remarks

The source's claims beyond the statement above. Wang, Audibert and Munos state that the bound matches their upper
bounds up to logarithmic factors, except when $\beta < 1$ and $\mu^* < 1$, where they leave open whether their rate can
be improved (Theorem 3 and the text around it, p. 7). The text writes that rate as $n^{\beta/2}$, which is how many
arms UCB-F draws, up to constants, while their Theorem 2 gives $\sqrt n$ times a logarithmic factor there (p. 6). No
source settles these upper bounds, and so the comparison: Theorems 1, 2 and 4 assume an exploration sequence with
$2 \log(10 \log t) \le E_t \le \log t$, which no sequence satisfies for $2 \le t < 8100$ (pp. 4, 6 and 7).

## Sources

- Y. Wang, J.-Y. Audibert and R. Munos, "Algorithms for infinitely many-armed bandits", in *Advances in Neural Information Processing Systems 21* (NeurIPS 2008); cited by the printed pages of the HAL version, which adds the appendices, <https://hal.science/hal-00830178>: Theorem 3 (p. 7) and its proof (Appendix A, p. 9).
  - **The constant $c_2$.** The source names $c_2$ from its inequality (2), which it deduces from the mean-reward assumption (p. 3). The proof uses only the upper bound of (2), which the page states as its hypothesis on $c_2$.
  - **Rounding and $n \ge 2$.** For a real $\kappa$, $\Pr(\bar K \ge \kappa) = (1 - p)^{\lceil \kappa \rceil}$, where the source writes $(1 - p)^\kappa$. With $p \le 1/\kappa$ this is at least $(1 - 1/\kappa)^{\kappa + 1}$. For $n \ge 2$, $\kappa > 1$ and this is bounded below by a positive constant that depends only on $\beta$. For $n = 1$, $\kappa = 1$ and the argument gives nothing, so the page states the bound for $n \ge 2$.
