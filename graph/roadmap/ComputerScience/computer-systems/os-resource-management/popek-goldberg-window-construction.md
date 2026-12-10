# Popek goldberg window construction

Restricted sufficiency construction: when sensitive instructions are
privileged, the PSW codec is lawful (`hCodec`), every memory trap has the
cell-0/cell-1 shape, and whether a step memory-traps depends neither on the
mode nor on where a window that fits in memory is relocated (`hTrap`), steps
are local to the accessible section (`hLocal`), dispatcher, allocator, return,
and table lookup are expressible, and memory has at least six cells (`hRoom`),
a window virtual machine monitor (in the sense of `ExistsWindowVMM`) may be
constructed. The equivalence obtained covers one-cell-window guest
states, one guest step at a time; it is not the full equivalence
property of Popek and Goldberg's Theorem 1.
