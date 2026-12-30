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

## Sources

- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts
  in Mathematics 227, Cambridge University Press, 2022, §5.1 (functoriality and adjointness for
  invariant forms), §2.3 and §8.1.1, proof of Lemma 8.4 (additivity as part of exactness of the
  Lie functor).
- Mathlib, `Mathlib/LinearAlgebra/Dual/Defs.lean`, `LinearMap.dualMap_apply` and
  `LinearMap.dualMap_comp_dualMap` (precomposition), and `Mathlib/LinearAlgebra/TensorProduct/Lift.lean`,
  `LinearMap.liftBaseChangeEquiv` and `LinearMap.liftBaseChange_tmul` (both scalar extensions).
