# Jucys–Murphy elements

`jucysMurphy d k = ∑_{i < k} MonoidAlgebra.single (Equiv.swap i k) 1`,
with zero-based indices. This is `J_{k+1} = ∑_{1 ≤ i < k+1} (i, k+1)` in one-based
labels; index zero gives `J₁ = 0`.
