# Array

Array on branch `ℓ` at time `t`, indexed from zero at the leader.
Surviving insertions are read in decreasing insertion index (newest first), followed by
surviving ancestral spacers in their original order. Missing `Nat.nth` entries default
to zero; almost-sure infinitude in the theorem excludes missing ancestral entries.
