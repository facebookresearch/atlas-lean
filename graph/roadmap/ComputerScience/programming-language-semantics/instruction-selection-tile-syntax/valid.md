# Semantic validity of a tile

Relative to a pure expression evaluator `eval`, a statement
state transformer `effect`, and a target instruction step `step`, consider every well-sorted tree
matched by the tile and every starting address, source state `s`, and temporary store. Assume
that each hole address `addr ++ [i]` holds the value of that hole's tree at `s`. Instantiate the
template with the matched tree, the result address (`some addr` for an expression and `none`
for a statement), and the ordered hole addresses. Execute its code left to right using
`List.foldl step`. For an expression the final source state must still be `s` and the destination
must hold `eval tree s`. For a statement the final source state must be `effect tree s`. Both
cases preserve all temporaries outside the address prefix. The semantics are total functions;
control effects can be represented by changes to the source state.

## Sources

- Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Tiles as translations” and “Tiling branches”.
