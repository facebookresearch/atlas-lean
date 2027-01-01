# Pullback of holomorphic $1$-forms and the dual of the differential

Let $\alpha,\alpha':B\to B'$ and $\beta:B'\to B''$ be homomorphisms of complex abelian
varieties. The complex linear maps $d\alpha:Y_B\to Y_{B'}$ and
$\delta\alpha:D_{B'}\to D_B$ are adjoint for evaluation at the origin:

$$
(\delta\alpha\,u,v)_B=(u,d\alpha\,v)_{B'}\qquad (u\in D_{B'},\ v\in Y_B).
$$

For sums of homomorphisms, formed using the group law on $B'$, and for composition, one has

$$
\begin{aligned}
d(\alpha+\alpha')&=d\alpha+d\alpha', &
\delta(\alpha+\alpha')&=\delta\alpha+\delta\alpha',\\
d(\beta\circ\alpha)&=d\beta\circ d\alpha, &
\delta(\beta\circ\alpha)&=\delta\alpha\circ\delta\beta.
\end{aligned}
$$

For $K=\mathbb Q$ or $\mathbb C$, pullback extends uniquely to a $K$-linear map

$$
\operatorname{Hom}(B,B')\otimes_{\mathbb Z} K
\longrightarrow \operatorname{Hom}_{\mathbb C}(D_{B'},D_B),\qquad
\alpha\otimes c\longmapsto c\,\delta\alpha\quad(c\in K).
$$

Here $\operatorname{Hom}(B,B')$ is the abelian group of homomorphisms over $\mathbb C$ and
$K$ acts on the values of the linear maps via $K\subseteq\mathbb C$.

## Depends on

- [Evaluation, differential and pullback](forms-and-differentials-at-the-origin.md)
- [Tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Translation invariance and the perfect evaluation pairing](invariant-forms-and-evaluation.md)
- [Chain rule on manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)
- [Differential of the group law at the identity](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-groups-as-smooth-manifolds/mfderiv-mul-one-one-apply.md), for the sum of two homomorphisms
- [Interchanging tensor factors](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md)
- [Linear maps out of an extension of scalars](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md)

## Proof sketch

The adjointness is the definition of the pullback at the origin, $(\alpha^*u)_0=u_0\circ d\alpha$, as $\alpha(0)=0$. The
additivity of $d$ comes from the differential at $(0,0)$ of the group law $m:B'\times B'\to B'$, which is the addition of
$Y_{B'}$, applied to $\alpha+\alpha'=m\circ(\alpha,\alpha')$. It carries over to $\delta$ by the adjointness and the
perfectness of the pairings: for $u\in D_{B'}$ and $v\in Y_B$,

$$
(\delta(\alpha+\alpha')\,u,v)_B=(u,d\alpha\,v+d\alpha'\,v)_{B'}=(\delta\alpha\,u+\delta\alpha'\,u,v)_B .
$$

The rules for composition are the chain rule at the origin and $(\beta\circ\alpha)^*=\alpha^*\circ\beta^*$. As $\delta$ is
additive with values in complex vector spaces, it extends uniquely $K$-linearly to $\operatorname{Hom}(B,B')\otimes K$, and
the extensions still reverse composition.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>:
  Chapter I, proof of Theorem 7.2, p. 33 (the differential at the origin is additive in the homomorphism, which is not
  quite obvious).
- J. S. Milne, "Abelian varieties", in *Arithmetic Geometry* (G. Cornell and J. H. Silverman, eds.), Springer, 1986,
  103–150, <https://www.jmilne.org/math/articles/1986b.pdf>: proof of Theorem 8.2, p. 116 (the same, with a reference to
  Mumford, §4, p. 42).
- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts
  in Mathematics 227, Cambridge University Press, 2022, §5.1 (functoriality and adjointness for
  invariant forms), §2.3 and §8.1.1, proof of Lemma 8.4 (additivity as part of exactness of the
  Lie functor).
- Mathlib, `Mathlib/LinearAlgebra/Dual/Defs.lean`, `LinearMap.dualMap_apply` and
  `LinearMap.dualMap_comp_dualMap` (precomposition), and `Mathlib/LinearAlgebra/TensorProduct/Lift.lean`,
  `LinearMap.liftBaseChangeEquiv` and `LinearMap.liftBaseChange_tmul` (both scalar extensions).
