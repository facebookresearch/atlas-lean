# Q-learning converges with steps supported on a strictly increasing schedule

(Tsitsiklis 1994, Section 7: Theorem 3 for the Q-learning map, adapting Watkins and Dayan 1992,
the Theorem of Section 2). On a probability space with a filtration `ℱ` indexed by `ℕ`, let
`M` be a Markov decision process with finitely many states, finitely many actions (at least
one), real rewards and stochastic transition rows, and let `0 ≤ γ < 1`. Let `x` follow the
asynchronous update
with the Q-form Bellman operator `qBellman M γ` on state-action pairs and nonfuture reads, with
every delayed index `τ i j t` tending to infinity almost surely, with `x 0`, the steps `α`, the
delays `τ` and the noise `w` measurable as in Tsitsiklis's Assumption 2(a)-(c), noise
satisfying `IsCenteredNoise` with the envelope `Ae + Be * M₁(t) ^ 2`, and steps in `[0, 1]`.
Let `n i k ω` be a schedule of times for the pair `i`: almost surely `k ↦ n i k ω` is strictly
increasing for every pair and the step of each pair is `0` off its schedule (the times of its
successive updates, Watkins and Dayan's `n^{k+1}(x, a)`, form one such schedule). Suppose that
along the schedule of each pair the steps sum to infinity, so that infinitely many of them are
positive, and every squared-step partial sum is at most the deterministic `Ce` (Tsitsiklis's
Assumption 3(b), stronger than the square-summability in Watkins and Dayan's condition (3)).
Then almost surely `x(t)` converges to the optimal action values `optimalQ M γ hM hγ0 hγ1`.
