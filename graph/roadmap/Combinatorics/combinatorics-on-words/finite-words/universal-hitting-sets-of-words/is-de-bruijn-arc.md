# Arc of the de Bruijn graph

For `k`-mers `x y : Fin k → α`, there is an arc from `x` to `y`
when `y i = x ⟨i + 1, h⟩` for every index `i` with `h : i + 1 < k`, that is
`y = x₁ ⋯ x_{k-1} a` for the letter `a = y_{k-1}`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 2.1.2 (the de Bruijn graph `B_{Σ,k}`). https://doi.org/10.1089/cmb.2020.0432
