# Miss Transition

The transition weight of the consecutive-miss history chain from `x` to `y`, defined for every
real `p`: weight `p` at `missStep x true` (dose taken) plus weight `1 - p` at `missStep x false`
(dose missed). In the model range $0 < p < 1$ it is the chain's transition probability from `x` to
`y`.
