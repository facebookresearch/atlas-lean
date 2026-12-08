# Admissible Trace

Admissible sample path `R` of the network with pyramidal set `E` and synaptic
parameters `p`. Every spike train is locally finite. The AMPA current of neuron `k`
at time `t` is the sum, over the spikes `s` of the pyramidal cells `j` with `(j, k)`
connected and over the external spikes `s` of `k`, of the pulses
`J τ_m(k) / (τ_d − τ_r) · (exp(−(t − s − 1)/τ_d) − exp(−(t − s − 1)/τ_r))`
for `t ≥ s + 1` (and `0` before), where `J` is the efficacy of the presynaptic
population, or the external efficacy, on the population of `k`, and `τ_r`, `τ_d` are
the AMPA rise and decay times on that population. Its GABA current is the same sum
over the connected interneurons, with the GABA times. These pulse sums converge and
both currents are nonnegative. `V_k(t) = 18` exactly at the spike times of `k` and
`V_k(t) < 18` otherwise; `V_k` is continuous away from spikes and left-continuous at
each spike `s`, and `V_k = 11` on `(s, s + τ_rp(k)]`. Outside the intervals
`[s, s + τ_rp(k)]`, `τ_m(k) V_k' = −V_k + I_{A,k} − I_{G,k}`, with the derivative
taken within that set. Here `τ_m = 20`, `τ_rp = 2` for pyramidal cells and
`τ_m = 10`, `τ_rp = 1` for interneurons (ms, mV).

## Sources

- Mazzoni et al. (2008), Methods, Equations 1–5 and Table 3.
