# Hultman counts

Count permutations of $r$ letters with $m$ breakpoint cycles, unsigned
if `co` is true and signed otherwise. Prepend a fixed positive gene zero, permute the remaining
labels in reference order, and swap the ends of negative labels. Count components of the resulting
matching united with the reference matching. For $r=0$ the empty permutation has one cycle.

## Sources

- [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle Structures of Breakpoint Graphs* (§4, Hultman number formulas)](<https://doi.org/10.48550/arXiv.1503.05285>) (not read; unverified).
