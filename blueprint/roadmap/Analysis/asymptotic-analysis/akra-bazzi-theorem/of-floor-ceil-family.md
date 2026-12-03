# Floor-plus-ceiling family

Let `κ` be a finite nonempty type of
branches, and for every branch `i` let `0 < a i` and `1 < d i`. Let `0 < n₀`
with `d i / (d i - 1) ≤ n₀` for every `i`. Let `g` be nonnegative for `x ≥ 0`
and grow polynomially, let `T n > 0` for every `n < n₀`, and let
`T n = ∑ i, a i * T ⌊n / d i⌋₊ + ∑ i, a i * T ⌈n / d i⌉₊ + g n` for every
`n ≥ n₀`. Then `T` is an Akra-Bazzi recurrence with toll `g` and cutoff `n₀`
over the branches `κ ⊕ κ`, in which the floor child (`Sum.inl i`) and the
ceiling child (`Sum.inr i`) of branch `i` each have weight `a i` and ratio
`(d i)⁻¹`. The cutoff condition is what makes every ceiling child smaller
than `n` for `n ≥ n₀`.
