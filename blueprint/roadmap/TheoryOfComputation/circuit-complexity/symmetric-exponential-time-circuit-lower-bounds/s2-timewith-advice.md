# S2 TIMEWith Advice

Symmetric time with a fixed advice string `a n` shared by all inputs of length `n`.
The verifier receives `(advice, input, membership certificate, nonmembership certificate)`
in the canonical bitstring encoding. Its deterministic finite multi-stack machine halts
in at most `c₁ * T n + c₂` steps on every pair of certificates of exactly `T n` bits.
An honest certificate wins independently of the opposing certificate.

## Sources

- Russell and Sundaram, "Symmetric alternation captures BPP" (1998); Canetti, "More on BPP and the polynomial-time hierarchy" (1996).
