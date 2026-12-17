# Trap Cell Discipline

Trap discipline: every memory trap realizes the cell-0/cell-1 shape.
   `MemTrap` is the machine's address-development memory-trap predicate,
   supplied abstractly at this level because the abstract step function does
   not expose per-instruction memory accesses; nothing in this file ties it to the
   `AddressOk` rule (which enters only `VisibleMem`); it is constrained abstractly
   by `TrapCellDiscipline`.
   Address development and bounds checking do not depend on mode (the
   relocation-bounds register is always active), so matched states
   memory-trap together. Developed addresses come from the accessible section
   through the always-active relocation register, so memory trapping is invariant
   under relocating the section for windows that fit in memory (relocation +
   bound below `q`), where the physical half of the address rule is then
   relocation-independent.
