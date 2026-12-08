# Frequency counts minimum d

Frequency-based ABBA–BABA counts and the minimum D score of a trio.

Coordinates 0, 1, 2, 3 represent P1, P2, P3, O. Frequencies lie in [0, 1];
polarized counts assume an ancestral outgroup. The counts are real expected counts
under independent draws of one allele per population at each site, as encoded by
`sampleExpect` and its product factorization `sampleExpect_prod`. The BBAA expectation
uses `abbaPol` with coordinates (P3, P1, P2, O). No independence across sites is needed
to add expectations. `integral_eq_sampleExpect` supplies the probabilistic interpretation
for measurable independent Boolean draws with the specified marginals.

The three choices of P3 select the three pairs of totals. Ordering P1 and P2 gives
the absolute signed D, and `minimumD` minimizes normalized differences, not raw
numerators. All three denominators must be positive; no score is assigned when
this fails. The totals (1, 3, 6) illustrate the distinction.

For a fixed true tree arrangement without gene flow, the null clause uses a finite-edge
`DriftModel`, its square-integrability and orthogonality assumptions, explicit disjoint
P1–P2 and P3–O paths, integrable unpolarized expectations, and an ancestral outgroup.
It is the finite-site polarized consequence of
`DriftModel.integral_sampleExpect_abba_eq_baba`. The minimum is pointwise at most
absolute D in that arrangement. The null conclusion is equality of expected counts.
Selection of the arrangement and sign makes the score nonnegative; the page's warning
that this does not give a finite-sample expectation-zero statistic is interpretation,
not an additional expectation claim here. A significantly positive score assessed by
block jackknife is evidence of gene flow without knowing the trio topology; this
statistical interpretation is not an unconditional implication from a positive observed score.

With a polymorphic outgroup, complementary orientations give the unpolarized totals.
Their Green/Durand signed D is the negative of Patterson's four-population D with
numerator ∑ᵢ (pᵢ₁ - pᵢ₂)(pᵢ₃ - pᵢO) and denominator
∑ᵢ (pᵢ₁ + pᵢ₂ - 2pᵢ₁pᵢ₂)(pᵢ₃ + pᵢO - 2pᵢ₃pᵢO).
Swapping P1 and P2 reconciles the signs.

## Sources

- M. Malinsky, M. Matschiner, H. Svardal, “Dsuite — Fast D-statistics and related admixture evidence from VCF files”, Molecular Ecology Resources (2020), doi: 10.1111/1755-0998.13265; M. Malinsky, H. Svardal, A. M. Tyers et al., “Whole-genome sequences of Malawi cichlids reveal multiple radiations interconnected by gene flow”, Nature Ecology & Evolution 2 (2018), 1940–1955, doi: 10.1038/s41559-018-0717-x.
