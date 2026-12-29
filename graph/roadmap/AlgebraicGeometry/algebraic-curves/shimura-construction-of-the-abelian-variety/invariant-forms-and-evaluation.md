# Translation invariance and evaluation of holomorphic $1$-forms

Let $B$ be a complex abelian variety. For $x\in B(\mathbb C)$ write $t_x(y)=x+y$.
Every global holomorphic $1$-form $u\in D_B$ is translation invariant: $t_x^*u=u$ for every
$x$. In the frame obtained by translating tangent vectors from the origin, this says

$$
u_x\bigl((dt_x)_0 v\bigr)=u_0(v)\qquad (x\in B(\mathbb C),\ v\in Y_B).
$$

Evaluation at the origin is a complex linear isomorphism

$$
D_B\longrightarrow Y_B^\vee=\operatorname{Hom}_{\mathbb C}(Y_B,\mathbb C),\qquad u\longmapsto u_0.
$$

Thus $(\ ,\ )_B$ is a perfect pairing. In dimension zero both spaces are zero.

## Depends on

- [Holomorphic $1$-forms, tangent space and evaluation at the origin](forms-and-differentials-at-the-origin.md)
- [Vector field obtained by differentiating translations](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-algebra-of-a-lie-group/left-invariant-vector-field-of-a-vector.md), for $x\mapsto (dt_x)_0 v$

## Proof depends on

- [The exponential and the lattice of periods](../../abelian-varieties/gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md), for the compact connected complex torus in positive dimension
- [Constancy of holomorphic functions on a compact connected complex manifold](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/maximum-modulus-principle-on-complex-manifolds/holomorphic-on-compact-connected-is-constant.md), applied to $x\mapsto u_x((dt_x)_0 v)$ for each fixed $v$
- [The chain rule on manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md), for translations and their inverses

## Sources

- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts
  in Mathematics 227, Cambridge University Press, 2022, §5.1 (duality for invariant forms on a
  connected commutative complex Lie group) and Appendix C.2, proof of Lemma C.4, abelian variety
  case (the identification for global algebraic $1$-forms).
- Mathlib, `Mathlib/Geometry/Manifold/GroupLieAlgebra.lean`, `contMDiff_mulInvariantVectorField`
  (regularity of the translated fields), and `Mathlib/Geometry/Manifold/Complex.lean`,
  `MDifferentiable.apply_eq_of_compactSpace` (constancy of the holomorphic coefficients in this frame).
