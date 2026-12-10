# VMMap

Virtual-machine map with resource-qualified domain.

Placement parameters `cpCells` (control-program residence) and `vmCells` (VM
window) satisfy `cpCells + vmCells ≤ q`. The map is defined only on
window-supported guest states (entire accessible segment in the first
`vmCells` cells, default storage outside the window): equivalence modulo
resource availability. Programs needing more
than the window are outside the claim. The window is nonempty (`0 < vmCells`)
so the domain is nonempty.
The correspondence compares, per single guest step staying in the
window, only the host PSW, the visible memory, and cell 1; the virtual
PSW the guest believes in is not compared. The construction in
`popek_goldberg_window_construction` instantiates the window with a
single cell.
