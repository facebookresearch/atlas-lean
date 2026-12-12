# Mutation-weighted reproductive value

For replacement weights
`e : Matrix (Fin N) (Fin N) ℝ` and `u : ℝ`, the mutation-weighted reproductive value of site
`i` is `π^mut_i = z^mut_i / d°_i`, where `z^mut = meanFirstMutationWeight e u` and
`d°_i = ∑ⱼ e j i` (`deathProb e i`), with Lean's convention `x / 0 = 0`.

## Sources

- A. McAvoy and J. Wakeley, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, section "Reproductive value and identity by descent" (`π^mut_i := z^mut_i / d°_i`).
