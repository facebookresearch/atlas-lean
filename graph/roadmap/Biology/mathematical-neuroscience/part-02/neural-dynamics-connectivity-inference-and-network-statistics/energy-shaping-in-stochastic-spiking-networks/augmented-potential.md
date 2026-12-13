# Augmented Potential

Membrane potential of principal neuron `k` at time `t` on the joint sample path `ω` of the
network with the auxiliary circuits `I`: `b k + ∑ l, w k l * x_l + ∑ i ∈ I, u I i t ω k`, where
`x_l` is the state of principal neuron `l` at that time and `u I i t ω k` is the input from
circuit `i`. The random auxiliary inputs may depend on auxiliary activity and spike history,
rather than only on the principal state.
