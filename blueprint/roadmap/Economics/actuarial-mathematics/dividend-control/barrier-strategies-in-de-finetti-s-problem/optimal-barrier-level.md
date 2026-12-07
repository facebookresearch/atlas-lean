# Optimal barrier level

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$, suppose the [$q$-scale function](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) $W^{(q)}$ is continuously differentiable on $(0, \infty)$ and that $W^{(q)\prime}(0) := \lim_{x \downarrow 0} W^{(q)\prime}(x)$ exists in $[0, \infty]$. The optimal (candidate) barrier level is

$$a^* = \sup\{a \ge 0 : W^{(q)\prime}(a) \le W^{(q)\prime}(x) \text{ for all } x \ge 0\},$$

defined when this set is nonempty.

The hypothesis on $W^{(q)\prime}(0)$ is not a real restriction: for $q > 0$ the second source below records $W^{(q)\prime}(0+) = (q + \nu(-\infty, 0))/d^2$ when $X$ has bounded variation with drift $d$, $2/\sigma^2$ when $\sigma > 0$, and $\infty$ when $X$ has unbounded variation and $\sigma = 0$, so the limit always exists in $(0, \infty]$. It cites these values to earlier work; this page keeps them as a hypothesis.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): the problem and its barrier strategies.
- [Scale functions of a spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3 (definition of $a^*$, with $W^{(q)\prime}(0)$ understood as $\lim_{x \downarrow 0} W^{(q)\prime}(x)$). The source differs from the barrier level of Avram, Palmowski and Pistorius (2007), as it notes.
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 3.2, equation (3.5) and the sentences after it (values of $W^{(q)\prime}(0+)$, cited there to earlier work).
