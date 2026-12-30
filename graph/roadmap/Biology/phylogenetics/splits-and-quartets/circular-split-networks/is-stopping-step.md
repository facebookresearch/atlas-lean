# Is Stopping Step

Initialization and stopping conditions for the iterative branch of the circular split fit.
When some Crofton value is negative, the initial vector clips the values at zero. All iterates
through step $k$ are feasible, and $k$ is the first step at which the Euclidean norm of the
projected gradient is strictly below the tolerance $δ$. No update rule is imposed.

## Sources

- [D. Bryant and D. H. Huson, *NeighborNet: improved algorithms and implementation* (§§2–4) (not read; unverified)](<https://doi.org/10.3389/fbinf.2023.1178600>).
