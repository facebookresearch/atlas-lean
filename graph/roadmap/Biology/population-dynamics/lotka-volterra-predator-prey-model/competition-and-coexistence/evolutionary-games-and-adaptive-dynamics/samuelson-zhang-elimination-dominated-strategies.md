# Samuelson-Zhang elimination of iteratively dominated strategies under aggregate monotone dynamics

Along every interior trajectory of an aggregate monotonic selection dynamics, all strategies eliminated by iterated deletion of strictly dominated strategies vanish.

Let $G$ be a finite $n$-player game with mixed profiles $x = (x_1, \dots, x_n)$, and let $\dot x_{ih} = g_{ih}(x)x_{ih}$ be a regular selection dynamics. It is aggregate monotonic if for all $i$, $x$ and mixed strategies $y_i, z_i$, $u_i(y_i, x_{-i}) > u_i(z_i, x_{-i})$ implies $\sum_h(y_{ih} - z_{ih})g_{ih}(x) > 0$; the replicator dynamics is an example.

**Theorem (Samuelson and Zhang, 1992).** For every trajectory starting in the interior of the mixed-strategy polyhedron and every pure strategy $h$ of player $i$ that is deleted by iterated elimination of strictly dominated strategies (dominance by mixed strategies allowed),

$$
\lim_{t \to \infty} x_{ih}(t) = 0.
$$

For merely monotonic dynamics (growth rates ordered like pure-strategy payoffs) the same holds for strategies eliminated by iterated deletion of strategies dominated by pure strategies, while strategies dominated only by mixed strategies may survive.

## Depends on

None.

## Proof depends on

- [Nash's theorem](../../../../../GameTheory/noncooperative-games/price-of-anarchy/mixed-nash-equilibria-nonempty.md)
- [Gronwall inequality](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Aggregate monotonic and monotonic selection dynamics.
2. Comparison of logarithmic growth rates of dominated and dominating strategies along interior orbits.
3. Induction over rounds of iterated deletion and counterexamples for weaker dynamics.

## Sources

- [L. Samuelson and J. Zhang, *Evolutionary stability in asymmetric games*, J. Econom. Theory 57 (1992), 363-391](https://doi.org/10.1016/0022-0531%2892%2990041-F)
