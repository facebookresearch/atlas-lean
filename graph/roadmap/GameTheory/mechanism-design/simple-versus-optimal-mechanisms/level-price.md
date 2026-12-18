# The price at a level

For a real `S > 0`, `levelPrice S` is a price `p > 1` with
`R p = S`, given by the canonical inverse `AnonymousPricingConstant.Rinv`; since `R` decreases
strictly on `(1, ∞)`, it is the only such price. For `S ≤ 0` no price `p > 1` has `R p = S`, and
`levelPrice S = 2` is a fallback, not a solution: `R 2 = 2 log (4/3) > 0`.
