# F Pure Multiplicity Bound

Schwede's question (AimPL, Test ideals and multiplier ideals, Problem 2.45): a Noetherian
`F`-pure local ring of prime characteristic, dimension `d` and embedding dimension `v` has
multiplicity `e(R) = lim d! ℓ(R / 𝔪ⁿ) / nᵈ` at most `(v choose d)`, stated as
`limsup d! ℓ(R / 𝔪ⁿ) / nᵈ ≤ (v choose d)`, with `ℓ(R / 𝔪ⁿ)` MathlibExt's
`Ideal.hilbertSamuelFunction` of `𝔪`, which is `(Module.length R (R ⧸ 𝔪 ^ n)).toNat`
(`Ideal.hilbertSamuelFunction_eq_length_quotient` in
`MathlibExt.RingTheory.HilbertSamuel.FunctionBridge`).
