# Parse

Read a postfix token list onto a stack of terms: `0` pops `φ` and pushes `¬φ`; a binary
code `c ∈ {1, …, 5}` pops `ψ` and `φ` and pushes `φ ∘ ψ` for its connective `∘`; `6` and `7`
push the constants `0` and `1`; and `k + 8` pushes `xₖ`. The result is the single term left on
the stack, or `none` when a token lacks its operands or more than one term is left.
