# Helical Backbone

An ideal circular helical backbone, given by three real numbers and three points of
three-dimensional Euclidean space: the radius `radiusAngstrom` and the pitch `pitchAngstrom`,
both in ångströms, the residues per turn `residuesPerTurn` (the continuous residue-coordinate
advance in one complete turn), and the N, H and carbonyl O offsets `nitrogenOffset`,
`hydrogenOffset` and `carbonylOxygenOffset`. No condition is imposed on these six values.
Residues are indexed by `ℤ` in the N-to-C direction, and the offsets are fixed in a frame
rotating with each residue. Every residue has an N–H donor and a C=O acceptor; chain ends and
defects are omitted.
