# TD(0) policy evaluation converges with steps supported on a strictly increasing schedule

**TD(0) policy evaluation converges with steps supported on a strictly increasing
schedule** (an instance of Tsitsiklis 1994, Theorem 3; neither source states it as a theorem).
On a probability space with a filtration `ℱ` indexed by `ℕ`, let `M` be a Markov decision process
with finitely many states, real rewards and stochastic transition rows, let `0 ≤ γ < 1`, and
let `π` be a deterministic stationary policy. Let `x` follow the asynchronous update with the
Bellman operator `policyBellman M γ π` of `π` on states and nonfuture reads, with every delayed
index `τ i j t` tending to infinity almost surely, with `x 0`, the steps `α`, the delays `τ`
and the noise `w` measurable as in Tsitsiklis's Assumption 2(a)-(c), noise satisfying
`IsCenteredNoise` with the envelope `Ae + Be * M₁(t) ^ 2`, and steps in `[0, 1]`. Let
`n i k ω` be a schedule of times for the state `i`: almost surely `k ↦ n i k ω` is strictly
increasing for every state and the step of each state is `0` off its schedule (the times of its
successive updates form one such schedule). Suppose that along the schedule of each state the
steps sum to infinity, so that infinitely many of them are positive, and every squared-step
partial sum is at most the deterministic `Ce` (Tsitsiklis's Assumption 3(b), stronger than the
square-summability in Watkins and Dayan's condition (3)). Then almost surely `x(t)` converges
to the value
`policyValue M γ hM hγ0 hγ1 π` of `π`.
