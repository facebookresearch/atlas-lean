# Trail Properties

All decision levels are complete. Trail variables are distinct; their recorded levels are
nondecreasing, bounded by the final level, and returned by variable lookup for either polarity.
Each literal is true, false, or unassigned, never both true and false, and each decision is true
at its own level. Trail conflict is equivalent to unit inconsistency of the state. Earlier prefixes
are 1-consistent; at every 1-consistent prefix the recorded literals up to that level are exactly
the unit-derived literals. An entry whose level prefix is 1-consistent has its least derivation
level.
