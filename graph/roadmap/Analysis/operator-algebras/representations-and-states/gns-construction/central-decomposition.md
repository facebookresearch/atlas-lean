# Central decomposition of a state

Let $A$ be a unital complex $C^*$-algebra. Give its state space $S(A)$, the
positive linear functionals taking value $1$ at the unit, the weak-star
topology. Fix $\omega\in S(A)$ with GNS representation $\pi_\omega$ on
$H_\omega$ and cyclic unit vector $\Omega_\omega$ implementing $\omega$.
Let $M=\pi_\omega(A)''$ be the double commutant of the represented algebra
and write $Z(M)=M\cap M'$ for its center.

Let $\mu$ be a Borel probability measure on $S(A)$ with barycenter $\omega$,
meaning that

$$
\omega(a)=\int_{S(A)}\rho(a)\,d\mu(\rho)\qquad(a\in A).
$$

This is a **central decomposition** of $\omega$ if the algebra of functions
on the measure space identifies with the full center, not merely a subalgebra
of it: there is a star isomorphism
$\kappa_\mu:L^\infty(S(A),\mu)\to Z(M)$ satisfying

$$
\langle\Omega_\omega,\kappa_\mu(f)\pi_\omega(a)\Omega_\omega\rangle
=\int_{S(A)} f(\rho)\rho(a)\,d\mu(\rho)
$$

for every $a\in A$ and every essentially bounded measurable complex function $f$ modulo
$\mu$-almost everywhere equality. The inner product is linear in its second
argument. The isomorphism is complex-linear and preserves products, the unit
and the involution, which on functions is complex conjugation.

## Depends on

- [Unital complex C\*-algebra](../../c-star-seminorms-and-completions/unital-complex-c-algebras/a-complete-normed-star-algebra-with-the-c-identi.md)
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md)
- [Existence of a unit cyclic vector in the GNS space](exists-gns-cyclic-vector.md)
- [A star subalgebra equal to its double commutant](../../von-neumann-algebras/concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)
- [Von Neumann factors and factor states](../../von-neumann-algebras/concrete-von-neumann-algebras/factor-states.md): the center of the GNS von Neumann algebra.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the scalar integrals above.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with $p=\infty$.
- [Non-unital star algebra homomorphisms](../../../../Algebra/star-structures/non-unital-star-algebra-homomorphisms/statement.md): here the map also preserves the unit and is bijective.

## Proof depends on

None.

## Sources

- I. Ojima, K. Okamura and H. Saigo, *Derivation of Born Rule from Algebraic and Statistical Axioms*, Open Systems & Information Dynamics 21 (2014), 1450005. [arXiv:1304.6618v2](https://arxiv.org/abs/1304.6618v2), Definition 2.2 and Theorem 2.1 (state and GNS representation), §3, Theorem 3.1 and Definition 3.3 (central measure).
- I. Ojima and H. Saigo, *Photon Localization Revisited*, Mathematics 3 (2015), 897–912. [arXiv:1507.06772v1](https://arxiv.org/abs/1507.06772v1), §4.3, Theorem 4(iv), equation (9), and the paragraph defining the central decomposition on p. 11.
