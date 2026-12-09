# Continuous-rotamer design system

Residue positions `i : Fin n`, each with rotamers
`Rot i` and side-chain dihedral angles in `Dih i`. Each rotamer `r` at position `i` is a voxel
`voxel i r` of dihedral angles that contains its modal conformation `modal i r`. The energy of a
conformation is built from a template energy $E_t$ (`templateEnergy`), an internal energy
`internalEnergy i r x` of rotamer `r` at position `i` with dihedrals `x`, and a pairwise energy
`pairEnergy i r j s x y` of rotamer `r` at position `i` with dihedrals `x` and rotamer `s` at
position `j` with dihedrals `y`. The pairwise energy does not depend on the order of the two
residues, and each energy is bounded below on its voxels, so that its infimum there is a lower
bound.

## Sources

- P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers", PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section "Results", subsections "Rigid DEE criterion", "MinDEE" and "Interval MinDEE".
