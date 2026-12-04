# Ex post mechanisms are pricing mechanisms

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md), a deterministic mechanism $(x, t)$ is an ex post mechanism if and only if it is a pricing mechanism, up to the allocation of buyer $i$ at the profiles with $v_i = p_i(v_{-i})$. In it, the price to buyer $i$ is the least valuation that procures him a unit, $p_i(v_{-i}) = \inf\{v_i \in [0, \bar v) : x_i(v_i, v_{-i}) = 1\}$, and $x_i(v_i, v_{-i})$ is nondecreasing in $v_i$ (condition (M)). A profit-maximizing seller sets every subsidy to zero.

## Proof sketch

*If.* Fix $v_{-i}$. A buyer with $v_i > p_i$ gets $v_i - p_i + s_i \ge s_i$ by reporting truthfully and $s_i$ by any report that gives no unit, and every report that gives a unit costs the same; the case $v_i < p_i$ is symmetric. Ex post individual rationality holds since $s_i \ge 0$.
*Only if.* Fix $v_{-i}$. Truthful reports that give a unit must all pay the same amount $T_1$, and those that give none the same $T_0$, since otherwise a type would mimic the cheaper one. With $s_i = -T_0$, ex post individual rationality at a type without a unit gives $s_i \ge 0$; if no type gets a unit, take $p_i = \bar v$. A type $v_i$ with a unit satisfies $v_i - T_1 \ge -T_0$ and a type without one satisfies $-T_0 \ge v_i - T_1$, so with $p_i = T_1 - T_0$ types above $p_i$ get a unit and types below do not. If some type has no unit, then $p_i \ge 0$; if every type has a unit, set $p_i = 0$ and $s_i = -T_1$, which is nonnegative by ex post individual rationality at $v_i = 0$. Then $p_i$ is the infimum of the valuations procuring a unit, and subsidies only lower profit.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)

## Proof depends on

None.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section I, Lemma 1, condition (M) and formula (1) (p. 512).
