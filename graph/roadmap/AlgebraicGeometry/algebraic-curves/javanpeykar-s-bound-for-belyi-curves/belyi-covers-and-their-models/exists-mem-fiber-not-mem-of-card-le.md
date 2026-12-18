# A fibre with a point outside a small set

Let `F : ℕ → Finset α` be a family of finite
sets (the fibres `π⁻¹(aᵢ)`) that are pairwise disjoint for `i ∈ [1, d²]` and have `d` elements
each, and let `W` be a finite set (the Weierstrass points) with at most `g³ - g` elements, where
`1 ≤ g ≤ d`. Then some `F i` with `1 ≤ i ≤ d²` has an element outside `W`.

The fibres have `d² · d = d³ ≥ g³ > g³ - g` points in all, so this is the case `I = [1, d²]` of
`Finset.exists_mem_notMem_of_card_lt_mul`. Source: A. Javanpeykar, *Polynomial bounds for
Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), proof of Theorem 4.5.2,
p. 123: "Since the number of Weierstrass points on Y is at most g³ − g, there exists an integer
1 ≤ i ≤ (deg π)² such that the fibre π⁻¹(aᵢ) contains a non-Weierstrass point".
