# Single-cell contact matrix of the threshold model

For a contact threshold `dc` and a
haploid structure `X`, the entry `(i, j)` of `contactMatrix dc X` is `1` when `i ≠ j` and
`dist (X i) (X j) ≤ dc`, and `0` otherwise.

## Sources

- S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024), Section 2.2 and Section 3 (threshold model with contact distance `d_c`).
