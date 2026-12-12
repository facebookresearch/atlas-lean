# Ons State

The joint Online Newton Step recursion: `onsState K g γ ε x0 0 = (x0, ε • 1)` and
`onsState K g γ ε x0 (t + 1) = (genProj K A' y, A')` with `A' = A + vecMulVec gt gt` and
`y = x - γ⁻¹ • A'⁻¹ *ᵥ gt` for `gt = g t x`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9.
