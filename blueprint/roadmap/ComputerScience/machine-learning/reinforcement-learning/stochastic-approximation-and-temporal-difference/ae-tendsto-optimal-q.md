# Q-learning converges

**Q-learning converges** (Tsitsiklis 1994, Section 7: Theorem 3 for the Q-learning map,
which gives the discounted case of Theorem 4(a) once the sampled noise satisfies
Assumption 2(d)-(e), in reward form; it adapts Watkins and Dayan 1992, the Theorem of
Section 2). On a probability space with a filtration `ℱ` indexed by `ℕ`,
let `M` be a Markov decision process with finitely many states, finitely many actions (at least
one), real rewards and stochastic transition rows, and let `0 ≤ γ < 1`. Let `x` follow the
asynchronous update with the Q-form Bellman operator `qBellman M γ` on state-action pairs and
nonfuture reads, with every delayed index `τ i j t` tending to infinity almost surely, with
`x 0`, the steps `α`, the delays `τ` and the noise `w` measurable as in Tsitsiklis's
Assumption 2(a)-(c), noise satisfying `IsCenteredNoise` with the envelope
`Ae + Be * M₁(t) ^ 2`, steps in `[0, 1]`, divergent step sums, and every squared-step partial
sum at most the deterministic `Ce`. Then almost surely `x(t)` converges to the optimal action
values `optimalQ M γ hM hγ0 hγ1`. The divergent step sums update every pair infinitely often
(`MetaMathlibExt.frequently_pos_of_tendsto_sum`).
