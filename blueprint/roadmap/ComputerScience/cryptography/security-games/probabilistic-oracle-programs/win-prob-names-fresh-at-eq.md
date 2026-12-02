# A run names position `p`, in rewinding form

The probability that a run of `A` (coins from
`X`, uniform tape) names `p` at a fresh query is the probability that `replayBit A p x v` holds for
`x` drawn from `replayInput X` and an independent uniform answer `v`.
