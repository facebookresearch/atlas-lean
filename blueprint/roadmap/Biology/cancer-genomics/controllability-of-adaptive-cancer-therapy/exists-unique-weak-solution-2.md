# Existence and uniqueness of weak solutions of the lactate–damage system

**Existence and uniqueness of weak solutions of the lactate–damage system** (Cavalleri and
Miranville, Theorem 2.6 (i)). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`), and let `χ = (χ₁, χ₂)` be a control in
`U = [L²(0, T; H¹(Ω)) ∩ L^∞(Q)] × L^∞(Q)` (`Model.IsControl`) with `χ₂ ≥ 0` almost everywhere in
`Q`. Then the state system has a weak solution `s` (`Model.IsWeakSolution`, the source's
Definition 2.5, which includes `0 ≤ σ ≤ M` for some constant `M` and `β(z) ∈ L²(Q)`), and any two
weak solutions for `χ` have the same tumour density `φ`, lactate `σ`, displacement `u` and damage
`z` almost everywhere in `Q`.

The hypothesis `χ₂ ≥ 0` is added to the printed wording of Theorem 2.6 (i), "For every `χ ∈ U`,
the state system admits a unique solution in the sense of Definition 2.5". The lactate bound of
`Model.IsWeakSolution` asks for some constant `M`; Definition 2.5 reads `0 ≤ σ ≤ M` with
`M = M(M₀, S*)`.

## Sources

- G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1, Theorem 2.6 (i) and Definition 2.5.
