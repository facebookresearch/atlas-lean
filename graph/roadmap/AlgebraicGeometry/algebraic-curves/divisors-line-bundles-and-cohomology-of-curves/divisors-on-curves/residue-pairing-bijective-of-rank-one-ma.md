# Duality: `L(W - D)` is the space of Weil differentials of `D`

Assume that every nonzero
function has a principal divisor (`HasPrincipalDivisors K F`) and that every nonzero Weil
differential generates all Weil differentials uniquely (`WeilDifferentialRankOne K F`), and let
`φ` be a nonzero Weil differential in `Ω(W)` with `W` maximal: every `E` with `φ ∈ Ω(E)` has
`E ≤ W`. Then for every divisor `D`, `f ↦ f φ` (`AlgebraicCurve.residuePairing`) is a bijection
from `L(W - D)` onto `Ω(D)`.

## Sources

- A. V. Sutherland, *Introduction to Arithmetic Geometry* (MIT 18.782), Lecture #22 notes, 21 November 2013 (<https://math.mit.edu/classes/18.782/2023sp/LectureNotes22.pdf>), Lemma 22.17, p. 6, and Theorem 22.20 (Duality), p. 7: "For any divisor $D$ and canonical divisor $W = \operatorname{div} \omega$, the linear map $\varphi : L(W - D) \to \Omega(D)$ defined by $\varphi(f) = f\omega$ is an isomorphism of $k$-vector spaces".
