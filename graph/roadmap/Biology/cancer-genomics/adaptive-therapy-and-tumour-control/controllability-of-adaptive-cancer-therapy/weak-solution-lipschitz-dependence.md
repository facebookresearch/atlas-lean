# Lipschitz dependence of the lactate–damage state on the controls

**Lipschitz dependence of the lactate–damage state on the controls** (Cavalleri and
Miranville, Theorem 2.6 (iii)). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`). For every `R` there is a constant `C` such that, for controls `χ, χ'` with
`Model.ControlBound R χ`, `Model.ControlBound R χ'`, and `χ₂ ≥ 0`, `χ₂' ≥ 0` almost everywhere in
`Q`, and weak solutions `s` for `χ` and `s'` for `χ'` (`Model.IsWeakSolution`), each of the norms
`‖φ - φ'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}`, `‖σ - σ'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}`,
`‖u - u'‖_{H¹(0,T;H¹)}` and `‖z - z'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}` is at most
`C ‖χ - χ'‖_{L²(Q)}`, each component norm separately (`Model.DifferenceBound`).

The hypotheses `χ₂ ≥ 0` and `χ₂' ≥ 0` are added to the printed wording of Theorem 2.6 (iii),
"For every couple of controls `χ, χ̄ ∈ U_R` with associated solutions to the state system".

## Sources

- G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1, Theorem 2.6 (iii).
