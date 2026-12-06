# Conditional reward law given the next state

For a joint kernel `p` as above, the
conditional reward law `ρ_{x,a,x'}` is the reward slice `p(·, x' | x, a)` normalized by its
mass `P(x' | x, a)`. It is used only when `P(x' | x, a) > 0`, where it is a probability
measure; the page leaves it undefined at `P(x' | x, a) = 0` and no statement uses it
there.
