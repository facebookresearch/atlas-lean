# Bound `c` on the continuous-dependence norms

For two states `S₁`, `S₂`, with all
differences taken between the witnesses of `S₁` and `S₂` and `Q = cyl Ω T`:
* for `φ₁ - φ₂` (the source's `H¹(0, T; V*) ∩ L^∞(0, T; V) ∩ L²(0, T; W)`): the difference of
  the time derivatives satisfies `DualH1Bound` with `c`, the spatial derivatives up to order `1`
  have `L^∞(0, T; L²(Ω))` norm at most `c`, and those up to order `2` have `L²(Q)` norm at most
  `c`;
* for `μ₁ - μ₂` (the source's `L²(0, T; V)`): the spatial derivatives up to order `1` have `L²(Q)`
  norm at most `c`;
* for `a₁ - a₂` (the source's `H¹(0, T; V*) ∩ L^∞(0, T; H) ∩ L²(0, T; V)`): the time derivatives
  satisfy `DualH1Bound` with `c`, the order-`0` witness has `L^∞(0, T; L²(Ω))` norm at most `c`,
  and the spatial derivatives up to order `1` have `L²(Q)` norm at most `c`;
* for `n₁ - n₂` and `σ₁ - σ₂` (the source's `H¹(0, T; H) ∩ L^∞(0, T; V) ∩ L²(0, T; W)`): the
  time derivatives have `L²(Q)` norm at most `c`, the spatial derivatives up to order `1` have
  `L^∞(0, T; L²(Ω))` norm at most `c`, and those up to order `2` have `L²(Q)` norm at most `c`.

## Sources

- P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.32).
