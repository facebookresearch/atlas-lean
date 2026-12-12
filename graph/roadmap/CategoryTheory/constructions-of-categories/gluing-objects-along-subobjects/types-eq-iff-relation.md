# Types ι eq iff relation

For `D : GlueData (Type w)`, the selected `[HasMulticoequalizer D.diagram]`,
`i j : D.J`, `x : D.U i` and `y : D.U j`, `D.ι i x = D.ι j y` if and only if there is
`z : D.V (i, j)` with `D.f i j z = x` and `D.f j i (D.t i j z) = y`.
