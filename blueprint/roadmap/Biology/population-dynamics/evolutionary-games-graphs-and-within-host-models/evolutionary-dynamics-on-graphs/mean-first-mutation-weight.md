# Mean first-mutation weights of a neutral replacement model

For replacement weights
`e : Matrix (Fin N) (Fin N) ℝ` and `u : ℝ`, with `A = ancestralWalk e`,
`meanFirstMutationWeight e u i = (1 / N) ∑ⱼ u ((1 - (1 - u) • A)⁻¹) j i`: the average over the
sites `j` of the `(j, i)` entry of `u (1 - (1 - u) A)⁻¹`. Here `⁻¹` is Mathlib's matrix inverse,
which is `0` on a singular matrix, and `1 / N = 0` when `N = 0`.

## Sources

- A. McAvoy and J. Wakeley, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, Eq. (8) (`z^mut`).
