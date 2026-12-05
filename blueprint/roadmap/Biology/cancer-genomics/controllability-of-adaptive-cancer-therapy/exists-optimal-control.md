# Existence of optimal chemotherapy and lactate-targeting controls

**Existence of optimal chemotherapy and lactate-targeting controls** (Cavalleri and
Miranville, Theorem 3.1). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`), the cost data `Cd` the hypotheses (H10)–(H12) (`CostData.Hypotheses`), and
the admissible-set data `Ad` the conditions `C_ad > 0`, thresholds in `L^∞(Q)` and `U_ad`
nonempty (`AdmissibleData.Hypotheses`), with the lower threshold `χ̲₂ ≥ 0` almost everywhere in
`Q`. Then there are an admissible control `χ ∈ U_ad` (`AdmissibleData.admissible`) and a weak
solution `s` for `χ` (`Model.IsWeakSolution`) such that `𝒥(s, χ) ≤ 𝒥(s', χ')` (`Model.cost`) for
every admissible control `χ'` and every weak solution `s'` for `χ'`.

The hypothesis `χ̲₂ ≥ 0` is added to the source's admissible set, where
"`χ̲₁, χ̄₁, χ̲₂, χ̄₂ ∈ L^∞(Q)` are given threshold functions such that `U_ad` is nonempty"
(Section 1).

## Sources

- G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1, Theorem 3.1, with the problem (3.3) and the cost (1.4).
