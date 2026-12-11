# Bounds at all anonymous prices above a threshold are closed under weak limits

Let
finitely many bidders `ι` have independent values, bidder `i`'s value having law `ν x i`, a
probability measure on `ℝ` that depends on a parameter `x` in a topological space `X`; assume each
`x ↦ ν x i` is continuous for the weak topology on probability measures. For every real threshold
`c` and bound `B`, the set of `x` such that the expected receipt at every common price `p > c`,
ties accepting, is at most `B`,
`∫ v, anonymousReceipt p v ∂Measure.pi (fun i => ν x i) ≤ B`, is closed. The laws may be
unbounded, need no finite moments, regularity or densities, and may have atoms.

The conclusion need not hold for a single fixed price or for all `p ≥ c`: with one bidder of
deterministic value `t`, the bound `B = 0` at price `2`, or at every price `p ≥ 2`, holds exactly
when `t < 2`. At equality the bidder buys. For independent values, the refusal factors at a
tie-accepting price use `(-∞, p)`, not `(-∞, p]`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.4, Program (P0), constraint (C0), for the motivating normalized price bound. Its finite-price part takes `c = B = 1`. The closedness statement here is a consequence of weak convergence, not a theorem quoted from that paper.
