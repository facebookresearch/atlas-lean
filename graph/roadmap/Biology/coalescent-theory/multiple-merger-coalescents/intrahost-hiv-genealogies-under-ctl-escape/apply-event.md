# Apply Event

The list of cells after event `j`, which is event `j % 3` of the cell `c` at position `j / 3`:
for `0`, a new cell `c` (same class and ancestor) is appended; for `1`, a new cell of the next class
with the ancestor of `c` is appended; for `2`, the cell `c` is removed. The list is unchanged when
there is no cell at position `j / 3`.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12) and §2.4.
