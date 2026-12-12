# Window Equivalence

Window equivalence: window-supported guest states run as user code
through the injective map. Its first component identifies the map's instruction correspondence
with the control program's routine table, which is what ties `Efficiency` to direct execution.
Every host image is in user mode with cell 1
holding the shared supervisor entry encoding. This is weaker than the
equivalence property of Popek and Goldberg's Theorem 1: it is
single-step, restricted to the window, and compares only the host PSW,
visible memory, and cell 1 (see `VMMap`).
