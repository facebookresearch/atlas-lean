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

## Proof sketch

In coordinates, for $g=\dim B\ge 1$: by the exponential map, $B(\mathbb C)=Y_B/L$ for a full lattice $L$, the
differential of $\exp$ at $0$ being the identity. In linear coordinates $z_1,\dots,z_g$ on $Y_B$, a holomorphic
$1$-form on $Y_B/L$ pulls back to $\sum_i f_i\,dz_i$ with $L$-periodic holomorphic $f_i$, which are constant, as
holomorphic functions on the compact connected manifold $Y_B/L$. So every holomorphic $1$-form is invariant under
translation and determined by its value at the origin, and every linear form $\lambda$ on $Y_B$ is such a value, that
of the form $\sum_i\lambda(\partial/\partial z_i)\,dz_i$.

## Sources

- K. A. Ribet and W. A. Stein, *Lectures on Modular Forms and Hecke Operators*, version of January 12, 2017,
  <https://wstein.org/books/ribet-stein/main.pdf>: §13.2, p. 112 (by Theorem 13.1.4 a complex abelian variety is a
  complex torus $V/L$, and the $\mathbb C$-linear dual of $V$ is isomorphic to the space of holomorphic $1$-forms on it).
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>:
  Chapter I, Proposition 2.1, pp. 10–11 (the exponential map and its lattice).
- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts
  in Mathematics 227, Cambridge University Press, 2022, §5.1 (duality for invariant forms on a
  connected commutative complex Lie group) and Appendix C.2, proof of Lemma C.4, abelian variety
  case (the identification for global algebraic $1$-forms).
- Mathlib, `Mathlib/Geometry/Manifold/GroupLieAlgebra.lean`, `contMDiff_mulInvariantVectorField`
  (regularity of the translated fields), and `Mathlib/Geometry/Manifold/Complex.lean`,
  `MDifferentiable.apply_eq_of_compactSpace` (constancy of the holomorphic coefficients in this frame).
