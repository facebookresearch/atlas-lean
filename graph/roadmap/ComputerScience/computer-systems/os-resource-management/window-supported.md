# Window Supported

Window-supported guest states: the accessible section of the guest.

A guest state is in the VM-map domain when its entire accessible segment lies
in the first `vmCells` cells (bound below `vmCells`, relocation + bound below
`vmCells`) and its storage outside the relocation window holds the default
cell value: every physical cell strictly below `reloc`, or at or above
`reloc + bound + 1` (Nat arithmetic on physical indices below `q`), holds
`⟨0, hw⟩`. This is the paper's accessible section `E|r`: equivalence holds
modulo resources outside the window, which carry no guest information, and on
domain states visible memory reads exactly the supported window.
