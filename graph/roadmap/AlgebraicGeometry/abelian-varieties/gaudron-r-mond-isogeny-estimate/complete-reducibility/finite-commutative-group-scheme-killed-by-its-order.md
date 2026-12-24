# A finite commutative group scheme over a field is killed by its order

Let $G$ be a finite commutative group scheme over a field $k$, with structure morphism
$\pi \colon G \to \operatorname{Spec} k$ and identity section $e \colon \operatorname{Spec} k \to G$.
Write $n = \dim_k \Gamma(G, \mathcal O_G)$ for the order of $G$.

Even when $G$ is nonreduced, multiplication by $n$ is the zero morphism
$[n]_G = e \circ \pi \colon G \to G$. Equivalently, for every $k$-scheme $T$ and every
$x \in G(T)$, one has $nx = 0$ in $G(T)$.

## Depends on

- [Finite locally free commutative affine group schemes](../../../group-schemes/finite-locally-free/finite-locally-free-comm-affine-group-sc.md)
  over $\operatorname{Spec} k$

## Proof depends on

- [The Hopf algebra description of finite locally free commutative group schemes](../../../group-schemes/finite-locally-free/finite-locally-free-bicommutative-hopf-a.md),
  for the finite-dimensional commutative and cocommutative Hopf algebra of functions on $G$
- [Points of a finite free commutative and cocommutative Hopf algebra are killed by its rank](../../../../Algebra/associative-algebras/conv-pow-finrank-eq-one-of-is-cocomm.md)

## Sources

- J. Tate and F. Oort, [*Group schemes of prime order*](https://www.numdam.org/item/ASENS_1970_4_3_1_1_0/),
  Annales scientifiques de l'École Normale Supérieure (4) 3 (1970), 1–21, §1, pp. 2–3
  (order and multiplication by an integer) and pp. 4–5 (Deligne's theorem and proof),
  specialized to $\operatorname{Spec} k$.
- Mathlib, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/AlgebraicGeometry/Group/Affine.lean`,
  lines 268–295, `AlgebraicGeometry.Spec.mapMulEquiv`, for the identification of convolution
  with the group law on affine test schemes.
