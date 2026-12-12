# Sample Instruction

The five instruction forms of a fixed program over finitely many registers and an array of
stored words, with their meanings under `runSampleProgram`: `literal dst v` sets register `dst`
to `v % 2 ^ w`; `binary dst op lhs rhs` sets `dst` to `op.eval w` applied to registers `lhs` and
`rhs`; `load dst address` sets `dst` to the stored word at the index held in register `address`;
`branchLE lhs rhs target` jumps to instruction `target` if register `lhs` is at most register
`rhs`, and otherwise continues; `halt successor value` returns the contents of registers
`successor` and `value`.
