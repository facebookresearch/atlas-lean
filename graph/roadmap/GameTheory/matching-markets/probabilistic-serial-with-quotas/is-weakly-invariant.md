# Weak invariance

Let `φ` be any map from profiles of strict preferences over a finite
set of object types to real matrices indexed by agents and types. Its values need not be random
assignments. For each profile `≻`, agent `i`, type `a` and alternative strict preference `≻'_i`,
suppose the upper contour sets `U(≻'_i, a)` and `U(≻_i, a)` coincide and the two preferences
induce the same order on that set. Weak invariance means that replacing only `i`'s preference
leaves the entry for `i` and `a` unchanged: `φ_{i,a}(≻) = φ_{i,a}(≻'_i, ≻_{-i})`. The profile
update uses decidable equality of agents.

## Sources

- [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277 (Section 3, Definition 2)](<https://doi.org/10.3982/TE1010>) for mechanisms. The condition here extends to arbitrary matrix-valued maps on profiles.
