# Privileged

Privileged instruction, on matched states: for every supervisor/user pair
with the same storage, program counter, and relocation-bounds register on
which the instruction does not memory-trap, it traps from the user state,
and from the supervisor state it does not trap unless that state already
held its own encoded PSW in cell 0.
