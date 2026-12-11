# Ancestral walk of a neutral replacement model

For replacement weights
`e : Matrix (Fin N) (Fin N) ℝ`, `ancestralWalk e i j = e j i / d°_i`, where
`d°_i = ∑ₖ e k i` (`deathProb e i`), with Lean's convention `x / 0 = 0`. The source reads
`A i j` as the probability that the parent of the individual at `i` sat at `j`, given that `i`
died; that reading takes `e j i` to be the probability that the individual at `j` replaces the
one at `i` in one step, and `d°_i > 0`.

## Sources

- A. McAvoy and J. Wakeley, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, section "Reproductive value and identity by descent" (`Aᵢⱼ = e°ⱼᵢ / d°ᵢ`).
