# Parse

Read a postfix token list onto a stack of formulas: `0` pops `g` and `f` and pushes
`f ∧ g`, `1` pops `f` and pushes `¬f`, `2` pops `f` and pushes `F f`, and `k + 3` pushes the
atomic proposition `Pₖ`. The result is the single formula left on the stack, or `none` when a
token lacks its operands or more than one formula is left.
