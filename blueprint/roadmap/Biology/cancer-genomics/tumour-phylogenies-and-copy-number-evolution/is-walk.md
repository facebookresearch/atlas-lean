# Is Walk

`G.IsWalk u w ds`: the steps `ds` form a walk in `G_μ` from `u` to `w`. Each step traverses
its edge copy between the two ends of its edge, the first step leaves `u`, each later step leaves
the vertex the previous one entered, and the last enters `w`; the empty walk joins `u` to itself.
