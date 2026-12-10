# State

A state for a nonempty program of length `n`: a code memory `code` on the addresses below
`n`, a data memory `data` on all remaining addresses, a register file `registers` assigning a
word to each of the 32 registers, and a program counter `pc`. Words and the program counter are
natural numbers. The program's entry address is zero; an arbitrary state need not be at the
entry.
