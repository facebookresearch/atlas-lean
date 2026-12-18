# Target–decoy p-values from database scores

Let `T` and `D` be nonempty finite target
and decoy peptide databases, `BF h p` the measurable score of spectrum `h` against peptide `p`,
and `gen h` the peptide that generated spectrum `h`, on a probability space with measure `μ`. Put
`zT h = bestScore T hT (BF h · ·)`, `zD h = bestScore D hD (BF h · ·)` and
`H h = inDatabase T (gen h ·)`, and suppose `H h` is measurable for every `h`. Suppose (i) the
triples `(zT h, zD h, H h)` are independent under `μ` and identically distributed, and (ii) for
the spectrum `g` the law of `zT g` conditioned on `H g = false` equals the law of `zD g`, whose
distribution function is continuous. Then for every `u ∈ [0, 1]` the target–decoy p-value
`p_g = (1 + #{h | zT g ≤ zD h}) / (q + 1)` satisfies `|P(p_g ≤ u | H_g = 0) - u| ≤ 2 / q`.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 3 (definition of `H_g`) and Proposition 3.1, with its proof in Section S8.1 of the Supplement.
