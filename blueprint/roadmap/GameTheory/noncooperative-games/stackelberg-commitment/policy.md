# Signaling policy for a binary state

A policy announces `true` with probability
`stayTrue` when the state is `true`, and announces `false` with probability `stayFalse` when the
state is `false`; the pair `(stayTrue, stayFalse) ∈ [0, 1]²` describes the policy completely.

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011), 2590–2615; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.2 (a binary policy is a pair `p_a = π(s = A | r = A)`, `p_b = π(s = B | r = B)`).
