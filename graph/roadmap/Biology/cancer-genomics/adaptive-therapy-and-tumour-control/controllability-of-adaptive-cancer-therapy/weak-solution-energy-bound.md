# Energy estimate and lactate bound for the lactate–damage system

**Energy estimate and lactate bound for the lactate–damage system**, a consequence of
Theorem 2.6 (i)–(ii) of Cavalleri and Miranville, which the source states for bounded `C²`
domains; this statement assumes a `C³` defining function `ρ` of the domain `Ω` (`hρ3`). Let the
model `P` satisfy the hypotheses (H1)–(H9) (`Model.Hypotheses`). For every `R` there is a
constant `C` such that every weak solution `s` (`Model.IsWeakSolution`) for a control `χ` with
`Model.ControlBound R χ` (a bounded set of `U`) and `χ₂ ≥ 0` almost everywhere in `Q` has the
regularity `φ ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²) ∩ L²(0, T; H³)`, `u ∈ W^{1,∞}(0, T; H²)`,
`z ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²)` with every norm of the estimate (2.27) at most `C`
(`Model.EnergyBound C s`), and its lactate satisfies `σ ≤ C` almost everywhere in `Q`.

The hypothesis `χ₂ ≥ 0` is added to the printed wording of Theorem 2.6 (i)–(ii), whose parts
begin "For every `χ ∈ U`" and "For every `χ ∈ U_R`". The bound `σ ≤ C`, uniform over these
controls, is stated in addition to the estimate (2.27); Definition 2.5 reads `0 ≤ σ ≤ M` with
`M = M(M₀, S*)`.

## Sources

- G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1, Theorem 2.6 (i)–(ii), estimate (2.27), and Definition 2.5.
