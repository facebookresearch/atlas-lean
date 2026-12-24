# The kernel of a polarization as a quotient of period lattices

Let $A$ be a complex abelian variety of dimension $g$, $L$ an ample line bundle on $A$ and
$\varphi_L \colon A \to A^\vee$ the polarization it defines. Write $K(L) = \ker \varphi_L$;
its complex points are the $a \in A(\mathbb{C})$ for which translation by $a$ pulls $L$ back
to a line bundle isomorphic to $L$.

Let $\Omega_A = \ker \exp_A$ in the tangent space $t_A$ at the origin, and let
$E = \operatorname{Im} H$ for the Riemann form $H$ of $L$, linear in the second argument.
Define the lattice dual to $\Omega_A$ under $E$ by

$$\Omega_A^\sharp = \{v \in t_A : E(v,\gamma) \in \mathbb{Z} \text{ for all } \gamma \in \Omega_A\}.$$

Then the exponential map induces an isomorphism of finite abelian groups

$$\Omega_A^\sharp / \Omega_A \xrightarrow{\sim} K(L)(\mathbb{C}), \qquad
v + \Omega_A \longmapsto \exp_A(v).$$

For any ordered $\mathbb{Z}$-basis $b = (b_1, \ldots, b_{2g})$ of $\Omega_A$, set
$M_b = (E(b_i,b_j))_{i,j=1}^{2g}$. With the [Pfaffian](covolume-and-riemann-pfaffian.md)
defined by the top exterior power of $E$,

$$\operatorname{Pf}(M_b)^2 = \det M_b = \# K(L)(\mathbb{C}) = \deg \varphi_L.$$

For $g = 0$ the groups are trivial and the empty determinant and Pfaffian are $1$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), over $\mathbb{C}$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for $\varphi_L$
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $A^\vee$ and the identification of $\ker \varphi_L$ with $K(L)$
- [Theorem of the cube, theorem of the square and the seesaw principle](../../rigidity-line-bundles-and-duality/theorem-of-the-cube.md), item 5, for the group scheme $K(L)$
- [Isogeny of abelian schemes](../is-isogeny.md), for the degree
- [The exponential and the lattice of periods](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md), for $\exp_A$ and $\Omega_A$
- [The Riemann form of an invertible sheaf](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md), for $H$ and integrality of $E$ on periods
- [Covolume and the Pfaffian of the Riemann form](covolume-and-riemann-pfaffian.md), for the Pfaffian convention

## Proof depends on

- [The Riemann form of an invertible sheaf](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md), for the Appell–Humbert description of line bundles
- [The Riemann form is positive definite exactly for ample sheaves](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md), for nondegeneracy of $E$
- [Covolume and the Pfaffian of the Riemann form](covolume-and-riemann-pfaffian.md), for the absolute value of the Pfaffian
- [The equality case of Wirtinger's inequality](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/wirtinger-s-inequality-determinant-form/det-inner-map-apply-eq-one-iff.md),
  for the determinant of $E$ in a real orthonormal basis of $t_A$
- [The determinant formula for subgroup index](../../../../LinearAlgebra/bases-and-dimension/indices-of-sublattices-of-free-abelian-groups/the-determinant-formula-for-subgroup-index.md), for the index of the image of $\Omega_A$ in its integral dual under $E$
- [The order of an isogeny kernel equals the degree](../complete-reducibility/isogeny-kernel-order-equals-degree.md), for the scheme-theoretic order
- [The kernel of an isogeny is killed by its degree](../complete-reducibility/kernel-of-an-isogeny-is-killed-by-its-degree.md), for containment in the torsion of order dividing $\deg \varphi_L$
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for étaleness of that torsion in characteristic zero
- [A finite étale scheme over a separably closed field is constant](../../../group-schemes/constant-group-schemes/finite-etale-iso-constant.md), for counting complex points

## Sources

- C. Schnell, [*Abelian Varieties*](https://www.math.stonybrook.edu/~cschnell/pdf/notes/abelian-varieties.pdf),
  Stony Brook lecture notes, 2025, Theorem 4.1, p. 18 (Appell–Humbert), and the proof of
  Theorem 4.6, Step 4, p. 23 (linearity in the first argument; Schnell's alternating form is
  $-E$); Lemma 5.2 and the proof of Corollary 5.3, pp. 25–26 (determinant and normalized top
  exterior power of the alternating form); (6.2) and Lemma 6.3 with its proof, p. 28 (kernel,
  lattice quotient and order).
- J. S. Milne, [*Abelian Varieties*](https://www.jmilne.org/math/CourseNotes/AV.pdf), course
  notes, version 2.00 (2008), Chapter I, §7, p. 32, the paragraphs before and after Proposition
  7.1 (kernel in characteristic zero and fibre cardinality for a separable isogeny over an
  algebraically closed field), and §8, pp. 39–40, Proposition 8.14 and the construction following
  it (the isogeny for an ample line bundle and its kernel).
