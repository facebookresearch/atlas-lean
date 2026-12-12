# Population

The pathwise population recursion for supplied offspring counts `ξ` and immigration
counts `I`: generation zero consists of its immigrants; each subsequent population consists
of the previous generation's children and the new immigrants. Its size satisfies `Z₀ = I₀`
and `Zₙ₊₁ = (∑ a ∈ population n, ξ n a) + Iₙ₊₁`, including when `Zₙ = 0`.
It is a genealogical GWPI when the offspring counts have a common probability law, the
immigration counts have a common probability law, and all these counts are jointly independent.
The recursion itself imposes no distributional or measurability conditions.
