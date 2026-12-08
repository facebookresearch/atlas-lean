# Genealogy

Genealogy data on `Ω`, with no constraint imposed: for each cell `a`, a birth time `birth a` and
a lifetime `lifetime a` in `[0, ∞]`, a path `path a` in `State g` indexed by time elapsed since
birth, and a flag `divides a` (true for a division, false for a death). The conventions that unborn
cells have infinite birth time, that cells without an event have infinite lifetime, and that paths
continue the diffusion after the event are imposed, almost surely, by `IsBranchingSDE`.
