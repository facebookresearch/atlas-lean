# Positions examined by the alpha-beta scan

`alphaBetaVisitsList p a b pos i ts` runs the
scan `alphaBetaList p a b ts` over children of the position `pos`, the first of which is child
number `i`. It returns the value the scan returns, together with the positions examined by the
children the scan evaluates, in order. As in `alphaBetaList`, the maximizer replaces `a` by
`max a v` and the minimizer replaces `b` by `min b v`, where `v` is the value returned for
the child, and the scan stops as soon as `b ≤ a`.
