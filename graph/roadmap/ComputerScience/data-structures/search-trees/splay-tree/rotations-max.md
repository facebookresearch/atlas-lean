# Number of rotations performed by `splayMax`

`rotationsMax t` counts the single
rotations performed by `SplayTree.splayMax t`: one for a zig step and two for a
zig-zig step, mirroring the recursion of `splayMax` (Sleator and Tarjan, §2, for the
maximum). No ordering is needed.
