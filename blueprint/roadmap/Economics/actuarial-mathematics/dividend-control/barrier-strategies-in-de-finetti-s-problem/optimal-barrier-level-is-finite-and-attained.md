# The optimal barrier level is finite and attained

Under the assumptions of the [optimal barrier level](optimal-barrier-level.md) (discount rate $q > 0$, $W^{(q)}$ continuously differentiable on $(0, \infty)$, $W^{(q)\prime}(0)$ $= \lim_{x \downarrow 0} W^{(q)\prime}(x) \in [0, \infty]$), suppose $W^{(q)\prime}(x) \to \infty$ as $x \to \infty$. Then the set

$$\{a \ge 0 : W^{(q)\prime}(a) \le W^{(q)\prime}(x) \text{ for all } x \ge 0\}$$

is nonempty and bounded, and $a^*$ belongs to it: $a^* < \infty$ and $W^{(q)\prime}(a^*) = \min_{x \ge 0} W^{(q)\prime}(x)$.

## Depends on

- [Optimal barrier level](optimal-barrier-level.md): $a^*$.

## Proof depends on

By the growth hypothesis there is $R > 1$ with $W^{(q)\prime}(x) > W^{(q)\prime}(1)$ for $x \ge R$; and if $W^{(q)\prime}(0) = \infty$ there is $\delta \in (0, 1)$ with $W^{(q)\prime} > W^{(q)\prime}(1)$ on $(0, \delta]$. So the infimum of $W^{(q)\prime}$ over $[0, \infty)$ is its infimum over $K = [0, R]$ (or $[\delta, R]$), a compact interval on which $W^{(q)\prime}$ (extended at $0$ by its limit when finite) is continuous.

- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): a continuous function on the nonempty compact interval $K$ attains its minimum there, so the set of minimizers is nonempty, closed (by continuity) and contained in $K$, and its supremum $a^*$ is a minimizer.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3 (the definition of $a^*$, and its finiteness from $\lim_{x \to \infty} W^{(q)\prime}(x) = \infty$).
