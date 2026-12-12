# Loss

The coefficient of a controlled region `j`'s allocation `x_j` in `susceptibleCount`:
`l_j = -η_j S_j (1 - β_j I_j - ρ ∑_{r ∈ N_j} p_jr + ρ ∑_{i ∈ V, j ∈ N_i} p_ij)`, where `ρ` is
`mobilityRatio` and `p` is `flowRate`. The last sum collects region `j`'s exchange contributions
to every controlled region.
