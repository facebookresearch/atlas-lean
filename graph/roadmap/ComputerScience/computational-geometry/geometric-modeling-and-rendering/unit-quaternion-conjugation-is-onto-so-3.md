# Unit quaternions represent rotations

**Setting.** Identify the pure quaternions with $\mathbb{R}^3$ through the basis $i, j, k$. For a unit quaternion $q$, with $\bar q = q^{-1}$ its conjugate, conjugation $v \mapsto q v \bar q$ is a linear isometry of the pure quaternions, and its matrix $\rho(q)$ in the basis $i, j, k$ has determinant $1$. Thus $\rho$ is a group homomorphism from the unit quaternions to $\mathrm{SO}(3)$, the group of real $3 \times 3$ matrices $A$ with $A^{\mathsf T}A = 1$ and $\det A = 1$.

**Theorem.** The homomorphism $\rho$ is surjective: every rotation of $\mathbb{R}^3$, that is, every matrix of $\mathrm{SO}(3)$, equals $\rho(q)$ for some unit quaternion $q$.

## Remarks

The source's claims beyond the statement above. The kernel of $\rho$ is $\{1, -1\}$: see [Unit quaternions with identity rotation matrix](../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-eq-one-iff.md). The homomorphism itself is the subject of [Unit quaternions map homomorphically into SO(3)](../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/exists-unitary-hom-special-orthogonal-gr.md).

## Sources

- J. B. Kuipers, *Quaternions and Rotation Sequences*, Princeton University Press, 1999
- J. Stillwell, *Naive Lie Theory*, Springer Undergraduate Texts in Mathematics, 2008, Sections 1.5 and 2.3, the source credited in the Lean docstring.
