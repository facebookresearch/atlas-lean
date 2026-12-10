# Behavior Sensitive

Behavior sensitive: relocation-shifted states execute differently.
   The shift is pinned by an explicit nonzero offset. Relative cell 1 is part
   of visible memory through the relocation register; physical cell 1 is
   deliberately not pinned across the shift, because an instruction whose behavior
   depends on the absolute trap-vector cell is location sensitive and must be
   detected by this comparison.
   The two states have the same bound, program counter, and visible memory
   (their modes may differ); neither execution memory-traps, and both keep
   their mode and relocation-bounds register.
