# Memory Transition

The transition weight of the finite-memory history chain from `x` to `y`, defined for every
real `p`: when the last `m` entries of `x` are the first `m` entries of `y`, it is `p` if the newest
entry of `y` is `true` and `1 - p` if it is `false`; otherwise it is `0`. In the model range
$0 < p < 1$ it is the chain's transition probability from `x` to `y`.
