# Run Sample Program

Execute `program` from instruction `pc` with registers `regs`. Each executed instruction,
including an indirect array read, costs one RAM step: one unit of fuel. Fuel `0`, a program
counter outside the program, or a memory index outside `memory` gives `none`. A `literal` value
is stored modulo `2 ^ w` and a `load`ed word unreduced; `branchLE lhs rhs target` continues at
`target` if register `lhs` is at most register `rhs`, and at the next instruction otherwise. A
`halt` returns the current contents of its two named registers, in order; that this pair is the
correct answer is the wanted theorem's claim, not the interpreter's. Lists model random-access
arrays; this counts abstract RAM steps, rather than the running time of Lean's list evaluator.
