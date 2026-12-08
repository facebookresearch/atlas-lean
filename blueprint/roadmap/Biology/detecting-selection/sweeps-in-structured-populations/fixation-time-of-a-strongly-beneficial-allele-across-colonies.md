# Fixation time of a strongly beneficial allele across colonies

**Fixation time of a strongly beneficial allele across colonies** (Theorem 2). Let `b` and
`ρ` form a migration model, let `ι` be a colony and let `μ(α) > 0` for large `α`. For large `α`,
let `X α` be a solution of (2.5) with selection `α`, migration `μ(α)` and founder in colony `ι`
under the probability measure `P α`, with fixation time `T_fix`. Write `a` for the forward rates
`a(i, j) = ρ_j b(j, i) / ρ_i`. As `α → ∞`:

1. if `μ ∈ Θ(α)`, then `(α / log α) T_fix → 2` in probability;
2. if `μ ∈ Θ(α^γ)` with `γ ∈ [0, 1]`, then `(α / log α) T_fix → 2 + S_{𝓘^{ι,γ}}` in probability,
   where `S_{𝓘^{ι,γ}}` is the fixation time of the deterministic epidemic on the graph of `a`
   (equal to `(1 - γ) Δ_ι` by `deterministicEpidemicTime_eq`);
3. if `μ(α) = 1 / log α` for large `α`, then for every probability measure `P'` and independent
   exponential variables `E_j` of rate `1` under `P'`, `(α / log α) T_fix` converges in
   distribution to `1 + S_{𝓙^ι}`, where `S_{𝓙^ι}` is the fixation time of the random epidemic on
   the graph of `a` driven by the clocks `E_j`.

## Sources

- Andreas Greven, Peter Pfaffelhuber, Cornelia Pokalyuk, Anton Wakolbinger, "The fixation time of a strongly beneficial allele in a structured population", *Electronic Journal of Probability* 21 (2016), <https://doi.org/10.1214/16-EJP3355>; preprint arXiv:1402.1769, <https://doi.org/10.48550/arXiv.1402.1769>. Numbering of the arXiv version: Section 2 (model, fixation probability, conditioned system, Theorem 1, Definition of the auxiliary epidemic processes, Theorem 2), Section 3 (ancestral selection graph, Proposition 3.1).
