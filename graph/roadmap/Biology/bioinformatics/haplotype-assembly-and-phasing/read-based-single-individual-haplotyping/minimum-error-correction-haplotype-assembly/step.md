# One step of the word RAM of the coverage-parameterized MEC statement

One RAM step: a halted
configuration is unchanged, and a missing instruction or `halt` halts. Otherwise the instruction at
the program counter is executed, every value written to a register or to memory is reduced modulo
`wordRange`, and the program counter advances by one, or is set to the chosen target by a jump.
