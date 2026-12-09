# Cut-off restriction of the minimum image convention

A molecular simulation with periodic boundary conditions replaces a finite sample by a space-filling box surrounded by translated copies of itself. Let the copies be indexed by the lattice $\Lambda \subset \mathbb R^d$ of integer combinations of $d \ge 1$ linearly independent box vectors, so that the images of a particle at $y$ are the points $y + v$ with $v \in \Lambda$, and let $\lambda(\Lambda)$ be its [first minimum](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md), the length of a shortest nonzero vector of $\Lambda$; it is attained and positive because $\Lambda$ is a lattice in a space of positive dimension. Short-range pair interactions are truncated at a cut-off radius $r_c > 0$, and the **minimum image convention** lets each particle interact only with the nearest image of every other particle.

**Lemma.** If $r_c < \lambda(\Lambda)/2$, then for all $x, y \in \mathbb R^d$ at most one image $y + v$, $v \in \Lambda$, lies in the closed ball of radius $r_c$ about $x$. When one does, it is the unique nearest image of $y$ to $x$. In particular, for a rectangular box with edge lengths $L_1, \dots, L_d$, where $\lambda(\Lambda) = \min_i L_i$, the condition is $r_c < \tfrac12 \min_i L_i$.

This is the unique-decoding-radius condition for the Euclidean lattice $\Lambda$, applied to the target $x-y$ with relative radius $\alpha = r_c/\lambda(\Lambda) < 1/2$ (Bennett and Peikert, Section 1, "Bounded Distance Decoding"). If the ball contains an image, the corresponding lattice point is the unique solution of that bounded-distance problem, and any closer image would also lie in the ball.

So under the condition, the truncated pair sum computed with the minimum image convention counts each interacting pair once, and no particle interacts with two copies of the same neighbour. For a triclinic box the condition is on the shortest lattice vector, which can be shorter than every box vector. The GROMACS manual writes its triclinic box with $\mathbf a = (a_x, 0, 0)$, $\mathbf b = (b_x, b_y, 0)$, $\mathbf c = (c_x, c_y, c_z)$, positive diagonal entries, $|b_x|, |c_x| \le a_x/2$ and $|c_y| \le b_y/2$. Its first cut-off condition bounds $r_c$ by half the shortest box vector; its extra restrictions are $r_c < \min(a_x, b_y, c_z)$ for grid search and $r_c < \tfrac12 \min(a_x, b_y, c_z)$ for simple neighbour search. Long-range electrostatics is not truncated in this way; lattice sums (Ewald summation and its mesh variants) handle it.

## Expansion

- Prove the lemma (derived; not stated in the cited sources).
- Show that GROMACS's first cut-off condition (half the shortest box vector) does not imply the lemma's hypothesis for its triclinic boxes, that its condition for simple neighbour search, $r_c < \tfrac12 \min(a_x, b_y, c_z)$, does, and that its condition for grid search, $r_c < \min(a_x, b_y, c_z)$, does not (derived).

Statement prerequisites:

- [First Minimum](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md)

## Sources

- H. Bennett and C. Peikert, *Hardness of Bounded Distance Decoding on Lattices in $\ell_p$ Norms*, 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 36, Section 1, "Bounded Distance Decoding", p. 36:2. This defines the radius as $\alpha\lambda_1(\Lambda)$ and states uniqueness for $\alpha < 1/2$; the lemma uses the Euclidean case $p=2$ and target $x-y$. doi:10.4230/LIPIcs.CCC.2020.36. <https://drops.dagstuhl.de/storage/00lipics/lipics-vol169-ccc2020/LIPIcs.CCC.2020.36/LIPIcs.CCC.2020.36.pdf>

- GROMACS development team, *GROMACS Reference Manual*, version 2026.4, chapter "Algorithms", section "Periodic boundary conditions": the minimum image convention for short-range non-bonded terms, the conditions on triclinic box vectors, Eqs. (10)–(12), and subsection "Cut-off restrictions", Eq. (13) (the cut-off below half the shortest box vector, justified there by the requirement that no two images fall within the cut-off), Eq. (14) (the weak extra restriction for grid search) and Eq. (15) (the stronger extra restriction for simple search). <https://manual.gromacs.org/current/reference-manual/algorithms/periodic-boundary-conditions.html>
