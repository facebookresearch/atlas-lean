# TD(0) policy evaluation converges

**TD(0) policy evaluation converges** (an instance of Tsitsiklis 1994, Theorem 3; neither
source states it as a theorem). On a probability space with a filtration `ℱ` indexed by `ℕ`,
let `M` be a Markov decision process with finitely many states, real rewards and stochastic
transition rows, let `0 ≤ γ < 1`, and let `π` be a deterministic stationary policy. Let `x`
follow the asynchronous update with the Bellman operator `policyBellman M γ π` of `π` on states
and nonfuture reads, with every delayed index `τ i j t` tending to infinity almost surely, with
`x 0`, the steps `α`, the delays `τ` and the noise `w` measurable as in Tsitsiklis's
Assumption 2(a)-(c), noise satisfying `IsCenteredNoise` with the envelope
`Ae + Be * M₁(t) ^ 2`, steps in `[0, 1]`, divergent step sums, and every squared-step partial
sum at most the deterministic `Ce`. Then almost surely `x(t)` converges to the value
`policyValue M γ hM hγ0 hγ1 π` of `π`. The divergent step sums update every state infinitely
often (`MetaMathlibExt.frequently_pos_of_tendsto_sum`).
