# Parse

Read a postfix token list onto a stack of formulas: `0` pops `ψ` and `φ` and pushes
`φ ∧ ψ`, `1` pops `φ` and pushes `¬φ`, `2` pops `φ` and pushes `□φ`, and `k + 3` pushes the
variable `uₖ`. The result is the single formula left on the stack, or `none` when a token
lacks its operands or more than one formula is left.
