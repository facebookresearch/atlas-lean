# A uniform margin above a changing productivity cutoff

Let $s$ be a positive real function on an open interval $I$ containing zero,
continuous at zero. Regard $s(t)$ as the productivity cutoff under a shock $t$.
Fix a lower bound $z_*>s(0)$ on the productivities under consideration. Put

$$
\eta=\frac{z_*-s(0)}{2},\qquad
\varepsilon=\frac{z_*-s(0)}{z_*+s(0)}.
$$

There exists $\delta>0$ with $(-\delta,\delta)\subseteq I$ such that for every
$|t|<\delta$ and every $z\ge z_*$,

$$
z-s(t)>\eta>0,\qquad \frac{z}{s(t)}>1+\varepsilon>1.
$$

Thus a markup defined only for relative efficiency greater than one can be
evaluated throughout this interval for all these firms. The interval may depend
on $z_*$, and no uniform conclusion for all $z>s(0)$ is asserted.

## Depends on

- [Monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md) for the relative efficiency convention.
- [Aggregate trade flows, profits and entry with variable markups](aggregate-trade-flows-profits-and-entry.md) for the productivity cutoff.
- Continuity at zero means that every neighbourhood of the value contains all values for sufficiently small shocks.

## Proof depends on

- A strict inequality between two continuous functions at a point persists in a neighbourhood of the point (Mathlib, `ContinuousAt.eventually_lt`), here with a constant upper bound.
- An open neighbourhood of zero on the real line contains a symmetric open interval about zero. Taking reciprocals reverses strict inequalities between positive numbers.

## Expansion

Check the definition of relative efficiency in the model. Use the midpoint of
$s(0)$ and $z_*$ as the upper bound for $s(t)$ before quantifying over $z$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Topology/Order/OrderClosed.lean`, lines 702–704, for persistence of a strict inequality. The two margin estimates are derived here.
