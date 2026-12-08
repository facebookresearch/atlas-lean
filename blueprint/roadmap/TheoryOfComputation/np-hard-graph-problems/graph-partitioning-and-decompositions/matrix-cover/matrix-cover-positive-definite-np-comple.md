# MATRIX COVER with a positive definite matrix is NP-complete

The decision problem MATRIX COVER with a positive definite matrix is NP-complete: it belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

The entries are nonnegative integers and the question asks for a sign vector with value at most
$K$. Garey and Johnson (1979), [MS13], comment, records the positive definite case for the printed
question with $\ge K$; for that direction the all-ones vector maximizes the sum, so the credited
$\le K$ question needs the following reduction from MAX CUT. For the adjacency matrix $A$ of a
nonempty simple graph on $n$ vertices, $A + nI$ is positive definite by strict diagonal dominance,
and its value on a sign vector is $n^2 + 2|E| - 4c$, where $c$ is the number of cut edges; so a cut
of size at least $k$ exists exactly when some sign vector has value at most $n^2 + 2|E| - 4k$.

Source: Garey and Johnson (1979), [MS13], comment (for the printed $\ge K$ question).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MATRIX COVER with a positive definite matrix belongs to NP](matrix-cover-positive-definite-mem-np.md), and [SAT reduces to MATRIX COVER with a positive definite matrix](sat-dec-poly-many-one-red-matrix-cover-p.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MATRIX COVER with a positive definite matrix](matrix-cover-positive-definite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MATRIX COVER with a positive definite matrix belongs to NP](matrix-cover-positive-definite-mem-np.md)
- [SAT reduces to MATRIX COVER with a positive definite matrix](sat-dec-poly-many-one-red-matrix-cover-p.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
