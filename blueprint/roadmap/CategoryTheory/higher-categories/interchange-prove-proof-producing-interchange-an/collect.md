# Collect

Collect true strand-interval generator `Item`s from 2-cell `e`, with
left whisker context width `lCtx.size` and right context `rCtx`. Splits at
`comp` and `bicategoricalComp`, distributes whiskering via `flatten1`, drops
structural heads via `isStructuralHead`, and records each generator's source/target
atom widths and position.
