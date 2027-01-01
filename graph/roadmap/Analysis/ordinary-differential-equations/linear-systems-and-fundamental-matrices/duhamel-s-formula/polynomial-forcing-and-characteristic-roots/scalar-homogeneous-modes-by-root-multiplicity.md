# Scalar homogeneous modes by root multiplicity

Let $P$ have distinct complex roots $\alpha_1,\ldots,\alpha_m$, of multiplicities $a_1,\ldots,a_m$. The functions

$$t^k e^{\alpha_jt},\qquad 1\le j\le m,\quad 0\le k<a_j,$$

are a basis over $\mathbb C$ of the complex-valued solutions of $P(D)x=0$ on $\mathbb R$. In particular there are $n=\deg P$ functions in this list, and it is the multiplicity of the individual root, not the order of the whole equation, that sets the exponent range for that root.

## Depends on

- [Characteristic polynomial at the driving exponent](characteristic-polynomial-at-the-driving-exponent.md)
- [Basis of a vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Jordan normal form](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)
- [Exponential of a nilpotent matrix](../../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-exp-eq-sum-of-is-nilpotent.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../exists-unique-has-deriv-at-eq-continuous.md): the companion state is the initial jet; complex coordinates may be regarded as pairs of real ones.
- [Characteristic polynomial of a scalar companion matrix](characteristic-polynomial-of-a-scalar-companion-matrix.md): after dividing $P$ by its leading coefficient, the Jordan block sizes at each root sum to that root's multiplicity. If $P$ is a nonzero constant, its kernel is zero and the list is empty.
- [First-coordinate degree bound for a companion Jordan block](first-coordinate-degree-bound-for-a-companion-jordan-block.md): summing the projected block contributions puts every scalar solution in the span of the listed modes.
- [Initial jets for scalar constant-coefficient equations](initial-jets-for-scalar-constant-coefficient-equations.md): each scalar solution is the first coordinate of a companion solution, and the scalar solution space has dimension $n$. Its containment in the span of the $n$ listed modes forces equality and linear independence.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=86), AMS Graduate Studies in Mathematics 140, §3.3, Theorem 3.7, (3.49)–(3.54), pp. 74–75; Jordan-block solution used in the proof, §3.2, (3.42), p. 70.
