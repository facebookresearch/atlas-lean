# Recursive utility for Thompson aggregators

For an aggregator $W : \mathbb{R}_+ \times \mathbb{R}_+ \to \mathbb{R}_+$ that is continuous and nondecreasing with $W(0, 0) = 0$, concave in its second argument at $0$, has
$W(x, 0) > 0$ for $x > 0$ and admits a continuous $f$ with $W(x, f(x)) \le f(x)$, there is exactly one recursive utility $u(x) = W(x_0, u(\sigma x))$ on
consumption streams bounded away from zero that is continuous for the sup norm and bounded on every order interval. No uniform contraction
(Blackwell) property is needed, which covers the Koopmans–Diamond–Williamson aggregator in cases where the standard existence theorem does not apply.

## Idea

The time-$t$ utilities $v_t$ of a stream are the fixed point of $[TV]_t = W(x_t, v_{t+1})$. On each order interval the operator contracts the
Thompson (log-ratio) metric with a coefficient below one, but the coefficients approach one as the interval grows, so no single contraction
modulus exists. Working one order interval at a time still gives existence, uniqueness and continuity.

## Statements

- [Existence and uniqueness of recursive utility for Thompson aggregators](existence-and-uniqueness-of-recursive-utility-for-thompson-aggregators.md)
- [Koopmans–Diamond–Williamson aggregator](koopmans-diamond-williamson-aggregator.md)
- [Thompson aggregator and recursive utility](thompson-aggregator-and-recursive-utility.md) — the definitions

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Section 4.
