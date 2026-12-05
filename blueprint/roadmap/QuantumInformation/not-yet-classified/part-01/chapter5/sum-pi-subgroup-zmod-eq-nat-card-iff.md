# The (5.77) condition over `G = ∏ᵢ ℤ_{nᵢ}` holds iff it holds factorwise

**The (5.77) condition over `G = ∏ᵢ ℤ_{nᵢ}` holds iff it holds factorwise** (Nielsen & Chuang,
Exercise 5.26). With the standard characters `ZMod.stdAddChar (ℓᵢ · hᵢ) = e^{2πi ℓᵢ hᵢ / nᵢ}`, the
character sum over the hidden subgroup `K = ∏ᵢ K_{pᵢ}` attains its maximum `|K|` **iff each
per-factor sum attains `|K_{pᵢ}|`**.

The `DecidablePred` instance on `AddSubgroup.pi` that the source declares is declared
file-locally above.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 5.26; formalized by Axiomatic AI as `AddChar.sum_pi_subgroup_zmod_eq_natCard_iff` in `AxQM/ToMathlib/Analysis/Fourier/FiniteAbelian/SubgroupCharacterSum.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band small).
