# Target–decoy p-values counting decoys at most the target are uniform up to `2 / q`

Under
the hypotheses of `abs_cond_measureReal_empiricalPValue_le_sub_le`: target scores `zT h`, decoy
scores `zD h` and indicators `H h` (with `H h ω = false` encoding `H_h = 0`) are measurable, (i)
the triples `(zT h, zD h, H h)` are independent under the probability measure `μ` and identically
distributed, and (ii) for the spectrum `g` the law of `zT g` under `μ` conditioned on
`H g = false` equals the law of `zD g`, whose distribution function is continuous. Then for every
`u ∈ [0, 1]` the p-value `(1 + #{h | zD h ≤ zT g}) / (q + 1)`, written
`empiricalPValue (-zT g) (-zD)`, satisfies `|P(p_g ≤ u | H_g = 0) - u| ≤ 2 / q`.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1, with `p_g = [1 + ∑_{h=1}^q I{z_g^(T) ≥ z_h^(D)}] / (q + 1)`, and its proof in Section S8.1 of the Supplement.
