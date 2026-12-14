# Braverman's termination of integer linear loops

Termination of single-path linear loops over the rationals is decidable, and over the integers it is decidable for homogeneous loops, extending Tiwari's decidability result for loops over the reals.

**Theorem (Braverman, 2006).** Consider loops of the form $\mathbf{while} \ (B x > b) \ \mathbf{do} \ x := A x + c$, where $A$ is an $n \times n$ matrix, $B$ an $m \times n$ matrix, and $b, c$ vectors, all with rational entries, with strict or non-strict inequalities in the guard. It is decidable whether such a loop terminates for every initial value $x \in \mathbb Q^n$. It is also decidable whether a homogeneous loop, with $b = 0$ and $c = 0$, terminates for every initial value $x \in \mathbb Z^n$.

## Expansion

Braverman analyses the asymptotic behaviour of $A^k x$ via the Jordan normal form: for large $k$, the sign of each guard component along the orbit is determined by the dominant eigenvalues and their Jordan blocks, which partitions the space of initial values into finitely many semialgebraic regions. Non-termination is equivalent to the existence of a rational (or, in the homogeneous integer case, integer) point in a region whose dominant behaviour keeps all guard components positive; this reduces to deciding emptiness of semialgebraic sets with rational points, which is handled via density of rationals and homogeneity.

Key unstated prerequisites needed before this node is ready for formalization:

- Jordan normal form and asymptotic dominance in linear recurrences $A^k x$
- Decidability of the existence of rational and integer points in the relevant cones and semialgebraic regions

## Depends on

None.

## Proof depends on

- [Quantifier elimination over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md)

## Sources

- M. Braverman, "Termination of integer linear programs", in *Computer Aided Verification (CAV 2006)*, Lecture Notes in Computer Science 4144, Springer (2006), 372–385, [doi:10.1007/11817963_34](https://doi.org/10.1007/11817963_34) (main theorems).
