# Loewe response-equivalent dose

For dose–response curves `f g : ℝ → ℝ` and a dose `x`,
`equivDose f g x = f⁻¹ (g x)`: the dose of the compound with curve `f` matched to dose `x` of the
compound with curve `g`. Here `f⁻¹` is `Function.invFunOn f (Set.Ici 0)`: at a response `y` it is
a chosen dose `d ≥ 0` with `f d = y` when one exists, and an unspecified real number otherwise. In
the source's notation, `x₁^equiv(x₂)` is `equivDose f₁ f₂ x₂` and `x₂^equiv(x₁)` is
`equivDose f₂ f₁ x₁`.

## Sources

- S. Lederer, T. M. H. Dijkstra and T. Heskes, Front. Pharmacol. 9 (2018), 31, Section 2.2.1, Eqs. (4) and (5).
