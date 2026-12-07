# Target–decoy p-values are uniform up to `2 / q` under the null

For spectra
`h = 0, …, q - 1` on a probability space with measure `μ`, let `zT h` and `zD h` be the target and
decoy scores and `H h` the target-membership indicator, where `H h ω = false` encodes `H_h = 0`.
Suppose that all scores and indicators are measurable, that (i) the triples
`(zT h, zD h, H h)` are independent under `μ` and identically distributed, and that (ii) for the
spectrum `g` the law of `zT g` under `μ` conditioned on `H g = false` equals the law of `zD g`,
whose distribution function is continuous. Then for every `u ∈ [0, 1]` the target–decoy p-value
`p_g = (1 + #{h | zT g ≤ zD h}) / (q + 1)` satisfies `|P(p_g ≤ u | H_g = 0) - u| ≤ 2 / q`, where
the conditional probability is taken under `μ[|H g ⁻¹' {false}]`.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1 (`sup_{u ∈ [0, 1]} |P(p_g ≤ u | H_g = 0) - u| = O(q⁻¹)`, stated there for the count `∑_h I{z_g^(T) ≥ z_h^(D)}`, which is `abs_cond_measureReal_empiricalPValue_neg_le_sub_le`) and its proof in Section S8.1 of the Supplement.
