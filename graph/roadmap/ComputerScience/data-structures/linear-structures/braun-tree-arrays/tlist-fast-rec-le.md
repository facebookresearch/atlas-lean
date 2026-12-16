# Theorem 11.9

`Tlist_fast_rec` is linear:
`Tlist_fast_rec ts ≤ 14 * (∑_{t ∈ ts} |t|) + |ts| + 2`. Proof by induction
on the numNodes of `ts` (which decreases with each recursive call, (11.19)):
if `us = []` the cost is `|ts| + 2`; otherwise the book's equation
`Tlist_fast_rec ts = Tlist_fast_rec children + 5|us| + |ts| + 7`, the
induction hypothesis, and (11.19) give the bound (using `|us| ≥ 1`).
This is a bound on the modelled traversal (`Tlist_fast_rec`); it
does not include the initial numNodes-sum pass or the repeated filter
evaluations in the executable body (see the Cost model note in the
module header).
