# The online list-labeling problem

For `n ≤ m`, maintain at most `n` elements of a
totally ordered universe in `m` distinct slots in sorted order, allowing gaps. Insertions and
deletions are online, and an update may relocate stored elements. The relabeling cost counts
elements moved, including the element being inserted or deleted. Randomized choices are made
on prefixes of a fixed operation sequence chosen independently by an oblivious adversary.
The linear regime is `m = (1 + Θ(1)) n`, with positive constant-order relative slack;
the general parameterization is the exact equality `m = (1 + ε) n` for nonnegative `ε`.

The model starts empty, inserts fresh elements, and deletes present elements. Elements are
black boxes: admissible policies' distributions of sorted slot assignments factor through a
single kernel receiving only insertion/deletion ranks and past slot assignments. For a current
set of size `k`, insertion ranks lie in `1,…,k+1` and deletion ranks in `1,…,k`. Universe values
serve only to track element identity for storage and costs. This restriction applies to all
reachable legal histories, rather than only to automorphisms of the whole universe.
Costs compare the layouts before and after one operation, charging each moved survivor once
and charging placement or removal. Point-mass choices give deterministic policies.
Integer parameters satisfying the real slack equality are used directly, with no rounding.

## Sources

- Alon Itai, Alan G. Konheim, and Michael Rodeh, *A Sparse Table Implementation of Priority Queues*, ICALP (1981); Michael A. Bender, Alex Conway, Martín Farach-Colton, Hanna Komlós, William Kuszmaul, and Nicole Wein, *Online List Labeling: Breaking the log² n Barrier*, FOCS (2022), arXiv:2203.02763. The black-box rank model and the convention charging the inserted or deleted element follow the latter source.
