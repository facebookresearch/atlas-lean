# Noise contract

Two conditions on the conditional Lebesgue expectation `μ⁻[· | m]`,
which needs no integrability of `w`: `μ⁻[ofReal (w ^ 2) | m] ≤ ofReal B` and
`μ⁻[ofReal w | m] = μ⁻[ofReal (-w) | m]`, each almost everywhere. They are conditions (a) and (b)
of Tsitsiklis (1994), Lemma 1, for one step, when `w` is a.e.-measurable for the ambient
σ-algebra `m0`, `m ≤ m0` and `μ.trim` is σ-finite, as for a measurable noise and every σ-algebra
of a filtration under a finite measure. Then the conditional second moment of `w` given `m` is at
most `max B 0`, and the positive part `ofReal w` and the negative part `ofReal (-w)` have the same
conditional expectation. `ENNReal.ofReal` sends a negative `B` to `0`, so for a nonnegative
envelope `B` the bound is the bound by `B` itself, while where `B < 0` it asks the conditional
second moment to vanish, not to be at most `B`. Outside that setting the two conditions need not
mean this: if `m ≤ m0` fails or `μ.trim` is not σ-finite, `μ⁻[· | m]` is `0` and every `w`
satisfies the contract, and a nonnegative `w` that is not a.e.-measurable can satisfy it with
envelope `0` without being almost everywhere `0`. Square-integrable noise with the usual
conditions `μ[w | m] = 0` and `μ[w ^ 2 | m] ≤ B` satisfies it (`IsCenteredNoise.of_memLp`).
