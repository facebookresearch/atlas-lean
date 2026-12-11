# Flow decompositions

Let `tail head : E → V` be an arc network with vertices `s` and `t`,
`f : E → ℕ` an arc flow, `p : Fin k → List E` a family of arc lists and `w : Fin k → ℕ` a family of
weights. The pair `(p, w)` is a flow decomposition of `f` when every `p i` is a walk from `s` to
`t` (`IsArcWalk tail head s t (p i)`), every weight `w i` is positive, and every arc `e` satisfies
`f e = ∑ i, w i * (p i).count e`, written as the edge volume `edgeVolume p w e` over `ℝ`.

Occurrence counts take the place of the source's indicator `𝟏_{pᵢ}(e)`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 1 (displayed definition of a flow decomposition) and Section 3 (positive integer weights).
