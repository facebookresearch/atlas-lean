# Basin of attraction

**Basin of attraction** of `P`: the initial states from which every forward solution
converges to `P`. A state from which no forward solution exists (some states with `A < 0` blow up
in finite time) belongs to every basin; from nonnegative states forward solutions exist
(`exists_isSolution`), so statements about basins intersect them with the nonnegative
quadrant.
