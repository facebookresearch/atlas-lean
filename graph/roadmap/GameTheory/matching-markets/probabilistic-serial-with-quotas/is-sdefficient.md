# Sd-efficiency

Fix supplies for finite sets of agents and object types and a profile
`≻` of strict preferences. An arbitrary real matrix `P` with agents as rows and types as columns
passes the sd-efficiency test if there is no random assignment `R ≠ P` for these supplies such
that, for every agent `i`, row `R_i` stochastically dominates row `P_i` at `≻_i`. Only the
alternative `R` must be feasible; the test does not require `P` to be a random assignment.

## Sources

- [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277 (Section 2)](<https://doi.org/10.3982/TE1010>) for random assignments. The test here extends to arbitrary `P`.
