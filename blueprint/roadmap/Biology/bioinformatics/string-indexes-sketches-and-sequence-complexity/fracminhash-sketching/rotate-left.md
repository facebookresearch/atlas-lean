# Pure rotation of a word

For a word `x : Fin w → Fin σ`, it is `R(x) = x₁ ⋯ x_{w-1} x₀`,
the composite `x ∘ finRotate w`, whose letter `i` is `x (i + 1)` with indices modulo `w`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 3.3 (pure rotation `R(x) = S_{x₀}(x)`). https://doi.org/10.1089/cmb.2020.0432
