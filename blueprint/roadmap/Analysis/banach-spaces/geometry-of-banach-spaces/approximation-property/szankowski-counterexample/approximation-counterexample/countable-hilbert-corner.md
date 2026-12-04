---
declaration: theorem
---

# A contractive countable Hilbert corner

Every infinite-dimensional Hilbert space $H$ over $\mathbb K=\mathbb R$ or $\mathbb C$ has a closed subspace $H_c\cong\ell^2(\mathbb N,\mathbb K)$. Zero extension embeds $B_{\mathbb K}(H_c)$ isometrically into $B_{\mathbb K}(H)$, as the range of a projection of norm exactly one.

## Proof sketch

Recursively choose a vector outside the finite span of the previous ones, subtract its finite-span orthogonal projection, and normalize. The resulting countable orthonormal family has a separable infinite-dimensional closed span. Apply the existing Hilbert isometry theorem. If $i:H_c\to H$ and $p:H\to H_c$ are inclusion and orthogonal projection, define $E(S)=iSp$, $R(T)=pTi$. Both are contractions and $RE=I$, so $E$ is isometric and $ER$ is a contractive projection. It fixes the nonzero operator $E(I)$, giving norm one.

## Depends on

- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)
- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](../../../../../hilbert-spaces/separable-hilbert-spaces/separable-hilbert-iso-l2.md)

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Finite-dimensional subspaces are complete](../../../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Orthogonal projections are contractions](../../../../../hilbert-spaces/orthogonal-projections/orthogonal-projection-norm-bound.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean), closed Hilbert subspace orthogonal projection; orthogonalProjectionOnto_norm_le.
- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Complex main construction, printed pp89–108; the stated field/corner consequence is derived here by the explicit comparison proof.
