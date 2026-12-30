# Ordinal fairness

Fix a profile `≻` of strict preferences over a finite set of object
types. For any real matrix `P = [p_{i,a}]` with agents as rows and types as columns, ordinal
fairness requires that for every type `a` and all agents `i` and `j`, if `p_{i,a} > 0` then
the row surpluses satisfy `F(≻_i, a, P_i) ≤ F(≻_j, a, P_j)`. No feasibility condition is imposed
on `P`.

## Sources

- [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277 (Section 3, Definition 1)](<https://doi.org/10.3982/TE1010>) for random assignments. The condition here extends to arbitrary real matrices.
