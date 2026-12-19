# Charnov's marginal value theorem

A forager meets patches of finitely many types $i$ with probabilities $p_i > 0$, $\sum_i p_i = 1$, spends a mean travel time $\tau > 0$ between patches, and gains $g_i(t)$ from residence time $t$ in a patch of type $i$, where the [real-valued gain function $g_i$ defined on $\mathbb R$](../../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/marginal-value/is-gain-family.md) vanishes at $0$, is nondecreasing and concave on $[0, \infty)$ and is differentiable on $(0, \infty)$. Its [long-run intake rate](../../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/marginal-value/intake-rate.md) for nonnegative residence times $t=(t_i)$ is

$$E(t) = \frac{\sum_i p_i\, g_i(t_i)}{\tau + \sum_i p_i t_i}.$$

**Theorem.** If $t^*$ with every $t_i^* > 0$ maximizes $E$ over all $t$ with every $t_i \ge 0$, then $g_i'(t_i^*) = E(t^*)$ for every patch type $i$: the marginal gain in each patch equals the maximal average rate. This is conditional on an interior maximizer; it neither asserts that one exists nor gives an equality at a boundary maximizer.

## Related topics

- [The marginal value theorem, sufficiency](../../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/marginal-value/is-max-on-of-deriv-eq.md): under the same hypotheses, if $t^*$ with every $t_i^* > 0$ satisfies $g_i'(t_i^*) = E(t^*)$ for every $i$, then $E(t) \le E(t^*)$ for every $t$ with every $t_i \ge 0$.
- [Uniqueness under strict concavity](../../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/marginal-value/eq-of-intake-rate-eq.md): under the sufficiency hypotheses, if every $g_i$ is strictly concave on $[0,\infty)$, any nonnegative allocation $t$ attaining $E(t)=E(t^*)$ equals $t^*$.

## Remarks

Charnov’s rule for an interior optimum is to leave a patch when its marginal capture rate falls to the habitat’s average capture rate.

## Sources

- Original result: E. L. Charnov, Optimal foraging, the marginal value theorem, Theor. Popul. Biol. 9 (1976), 129–136. <https://doi.org/10.1016/0040-5809(76)90040-X>
- É. Wajnberg, P. Bernhard, F. Hamelin and G. Boivin, *Optimal patch time allocation for time-limited foragers*, Behavioral Ecology and Sociobiology 60 (2006), 1–10. <https://doi.org/10.1007/s00265-005-0131-7>
- Background: D. W. Stephens and J. R. Krebs, *Foraging Theory*, Princeton University Press, 1986, Chapter 3.
- V. Calcagno, L. Mailleret, É. Wajnberg and F. Grognard, How optimal foragers should respond to habitat changes: a reanalysis of the Marginal Value Theorem, J. Math. Biol. 69 (2014). <https://doi.org/10.1007/s00285-013-0734-y>
