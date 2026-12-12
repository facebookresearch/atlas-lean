# Characterization of privately computable two-party functions

Kushilevitz characterized exactly which two-argument functions can be computed with perfect privacy against a semi-honest party: those whose function matrix decomposes recursively into monochromatic pieces.

**Theorem (Kushilevitz, 1992).** Let $f : X \times Y \to Z$ with $X, Y$ finite and let $M_f$ be its $\lvert X \rvert \times \lvert Y \rvert$ matrix. Call $M_f$ decomposable if it is monochromatic, or if its rows can be partitioned into two nonempty sets $X_1, X_2$ such that for every column $y$ the value sets $\{f(x,y) : x \in X_1\}$ and $\{f(x,y) : x \in X_2\}$ are disjoint and both submatrices are decomposable, or if the same holds with the roles of rows and columns exchanged. Then $f$ can be computed by a two-party protocol with perfect privacy against a single semi-honest party (each party learns nothing beyond its input and $f(x,y)$, even with unbounded computation) if and only if $M_f$ is decomposable. Equivalently, $f$ is privately computable if and only if $M_f$ contains no forbidden submatrix, that is, no non-monochromatic submatrix $X' \times Y'$ in which all rows are equivalent and all columns are equivalent, where two rows are equivalent if they are connected by a chain of rows each consecutive pair of which agrees in some column of $Y'$, and similarly for columns.

## Expansion

For sufficiency, the party whose rows (or columns) split announces which part its input lies in; since no output value crosses the split, this reveals only information implied by $f(x,y)$, and recursion finishes the computation. For necessity, show that in any perfectly private protocol, the existence of a forbidden submatrix forces some message to distinguish inputs that give the same output to the other party, which contradicts privacy by an inductive argument over protocol rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Perfect privacy of two-party protocols against semi-honest parties.
- Combinatorial rectangles and the protocol-tree view of communication.
- Forbidden-submatrix characterizations of decomposable matrices.

## Depends on

- [Two-party security against semi-honest adversaries](../two-party-security-against-semi-honest.md)

## Proof depends on

- [Two-party security against semi-honest adversaries](../two-party-security-against-semi-honest.md)

## Sources

- E. Kushilevitz, "Privacy and Communication Complexity", SIAM J. Discrete Math. 5(2) (1992), 273–284, [https://doi.org/10.1137/0405021](https://doi.org/10.1137/0405021) (main characterization theorem).
