# Phase Drift

The drift of the two-population phase model without light pulses. For natural frequencies `ω`
and phases `θ`, the drift of ventral neuron `k` (`Sum.inl k`) is
`ω (inl k) + (Kvv / Mv) ∑ⱼ sin (θ (inl j) - θ (inl k)) + (Kdv / Md) ∑ⱼ sin (θ (inr j) - θ (inl k))`,
and that of dorsal neuron `k` (`Sum.inr k`) is
`ω (inr k) + (Kdd / Md) ∑ⱼ sin (θ (inr j) - θ (inr k)) + (Kvd / Mv) ∑ⱼ sin (θ (inl j) - θ (inr k))`.
The sizes `Mv`, `Md` are positive integers and the couplings are real; the subscripts of a coupling
name its source cluster, then its destination, and each sum runs over every neuron of the source
cluster.
