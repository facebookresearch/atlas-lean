# Chvátal's conjecture, as a statement to prove

The statement that for every finite set $X$ and
every hereditary family $F$ of subsets of $X$ (one containing every subset of each of its members)
that contains a nonempty set, there is a point $x \in X$ such that every intersecting subfamily
$G \subseteq F$ (one in which any two distinct members meet) has at most as many members as the star
$\{A \in F : x \in A\}$, that is, `conjecture`.

The erdosproblems database (`data/problems.yaml` at commit 3c68f896, 5 December 2026) lists Erdős
Problem 701, which erdosproblems.com/701 calls "A problem of Chvátal [Ch74]", with the status
"falsifiable (Lean)" (informal status last updated 26 October 2026; formal status 29 November 2026);
the database's `CONTRIBUTING.md` at that commit defines "falsifiable" as "the problem is open, but
if false, can be disproven with a finitary counterexample" and "Lean" as "a solution has been
formalized in Lean".

Three unrefereed preprints of September 2026 claim proofs. Chang, Liu and Liu (arXiv:2609.19123v1,
submitted 16 September 2026) write in their abstract: "We prove Chvátal's conjecture, posed in 1972:
every hereditary family of subsets of a finite set has a largest intersecting subfamily that is a
star." Keevash (arXiv:2609.23595v1, submitted 20 September 2026) writes in his abstract: "We prove
Kahn's flow conjecture, which is a strong form of Chvátal's conjecture on the largest intersecting
subfamily of a downset." Ellis, Filmus and Friedgut (arXiv:2609.28404v1, submitted 23 September
2026) write in their abstract: "We give a short, direct (spectral) proof of Chvátal's conjecture".

## Sources

- the erdosproblems database, `data/problems.yaml` (Problem 701) and `CONTRIBUTING.md` at commit 3c68f89625581208d3f2b47d754403d5893ee74b (5 December 2026), https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml, and https://www.erdosproblems.com/701; F. Chang, H. Liu and M. Liu, A proof of Chvátal's conjecture via a sharp correlation inequality, arXiv:2609.19123v1 (16 September 2026, unrefereed), https://arxiv.org/abs/2609.19123v1; P. Keevash, On Kahn's flow conjecture, arXiv:2609.23595v1 (20 September 2026, unrefereed), https://arxiv.org/abs/2609.23595v1; D. Ellis, Y. Filmus and E. Friedgut, Chvátal's conjecture: a proof from The Book, arXiv:2609.28404v1 (23 September 2026, unrefereed), https://arxiv.org/abs/2609.28404v1.
