# Serre fibrations

A continuous map `p : E → B` is a Serre fibration if, for every `n ≥ 0`, a continuous
`g : Dⁿ → E` and a continuous `H : I × Dⁿ → B` satisfying `H (0, x) = p (g x)` for every `x`
have a continuous lift `L : I × Dⁿ → E` with `L (0, x) = g x` for every `x` and `p ∘ L = H`.
Here `Dⁿ` is the closed unit ball in Euclidean `n`-space (a point when `n = 0`); time is
the first coordinate.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §4.2, “Fiber Bundles,” Theorem 4.41 and the discussion immediately before its proof on the disk lifting property.
