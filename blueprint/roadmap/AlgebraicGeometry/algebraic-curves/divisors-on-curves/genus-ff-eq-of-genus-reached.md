# The genus is the maximum of `deg D - ℓ(D) + 1`

On a curve over `K` with a place, whose
constants are `K` (`ConstantsAreBase K F`), if `deg D - ℓ(D)` attains its maximum `γ - 1` at `D₀`
(`RiemannGenusReachedAt γ D₀`), then the genus `genusFF K F`, the index of specialty of the zero
divisor, is `γ`.

The proof: `genusFF K F = i(0)` (`AlgebraicCurve.genusFF_eq_indexOfSpecialty`), and Riemann's
theorem in index form at `D = 0` gives `i(0) = ℓ(0) - 1 + γ = γ`, as `ℓ(0) = 1`.

## Sources

- A. V. Sutherland, *Introduction to Arithmetic Geometry* (MIT 18.782), Lecture #22 notes, 21 November 2013 (<https://math.mit.edu/classes/18.782/2023sp/LectureNotes22.pdf>), Definition 22.1, p. 1: "The genus of the curve $C/k$ is defined by $g := \max\{r(D) + 1 : D \in \operatorname{Div}_k(C)\}$", and the remark after Definition 22.4, p. 2, that $i(0) = g$.
