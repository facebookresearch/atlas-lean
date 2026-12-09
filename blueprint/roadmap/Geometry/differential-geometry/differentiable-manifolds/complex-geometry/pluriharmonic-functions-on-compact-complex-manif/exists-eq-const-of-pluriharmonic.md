# Pluriharmonic functions on a compact connected complex manifold are constant

Let `M` be
a compact connected topological space charted on a complex normed space `E`, and let `f : M → ℝ`
be such that, in every preferred chart `φ = chartAt E x`, the function `F = f ∘ φ⁻¹` is of class
`C²` on the target of `φ` and its Hessian sum vanishes there:
`D²F(y)(v, v) + D²F(y)(i v, i v) = 0` for every `y` in the target of `φ` and every `v ∈ E`.
Then `f` is constant.

This applies for instance to a compact connected complex manifold, with the charts of a
holomorphic atlas, where this condition is `∂∂̄f = 0`; compatibility of the charts is not used,
and only the charts `chartAt E x` enter.

This is the lemma used in the proof of Proposition 2.1 of L. Moret-Bailly, *Pinceaux de variétés
abéliennes*, Astérisque 129 (1985), Chapitre II, p. 49 ("`f` est harmonique, donc `f = 1`"); the
proof takes a maximum and applies the strong maximum principle for planar harmonic functions on
the complex lines of a chart.
