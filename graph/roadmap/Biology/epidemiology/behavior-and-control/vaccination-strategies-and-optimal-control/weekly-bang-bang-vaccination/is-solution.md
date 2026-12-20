# Solutions of the controlled epidemic

`(s, x, V)` solves

`ṡ⁽ⁱ⁾ = -s⁽ⁱ⁾ fᵢ(x) - uᵢ s⁽ⁱ⁾`,  `ẋ⁽ⁱ⁾ = s⁽ⁱ⁾ fᵢ(x) e₁ + g(x⁽ⁱ⁾)`,  `V̇ = ∑ᵢ uᵢ nᵢ s⁽ⁱ⁾`

on `[0, T]` in integral (Carathéodory) form: `s`, `x` and `V` are continuous there and equal
their initial value plus the integral of the right-hand side. For a control that is measurable
and bounded this says exactly that the solution is absolutely continuous and satisfies the
equations almost everywhere.

## Sources

- L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II, system (1).
