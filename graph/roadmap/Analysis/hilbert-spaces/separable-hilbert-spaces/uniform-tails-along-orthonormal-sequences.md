# Uniform coefficient tails along every orthonormal sequence

Let $H$ be an infinite-dimensional separable Hilbert space over $\mathbb R$ or $\mathbb C$, with inner product linear in the second variable. A set $E\subseteq H$ is precompact if its norm closure is compact.

Hunter and Nachtergaele state the following in Theorem 9.17(a) (not read; unverified): if $E$ is precompact, then for every sequence $(e_n)_{n\ge1}$ in $H$ with $\langle e_m,e_n\rangle=\delta_{mn}$ and every $\varepsilon>0$, there is an integer $N\ge1$ such that

$$
\sum_{n>N}|\langle e_n,x\rangle|^2<\varepsilon\qquad\text{for all }x\in E.
$$

In this claim the cutoff may depend on the sequence and on $\varepsilon$, but not on $x$. The span of the sequence need not be dense.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md): no finite set spans $H$.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): use the norm topology.

## Proof depends on

- [The three exponent cases for a family of vectors](../../banach-spaces/sequence-spaces/membership-in-an-space/the-three-exponent-cases-for-a-family-of-vectors.md): `Orthonormal.inner_products_summable` puts the coefficients in $\ell^2$.
- [Squared $\ell^2$ norm as a sum of squared coordinates](../../function-spaces/rellich-kondrachov-theorem/norm-sq-eq-tsum.md): apply Bessel’s inequality (`Orthonormal.tsum_inner_products_le`) to differences, using `inner_sub_right`, to bound the distance between coefficient sequences by the distance between vectors.
- [The image of a compact subset under a map continuous on it](../../../Topology/compactness/compact-subsets/image-of-compact-subset.md)
- [A compact subset of a Hausdorff space is closed](../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [A closed subset of a compact space is compact](../../../Topology/compactness/closed-subset-compact.md): apply this in the compact image, using `IsCompact.of_isClosed_subset` for the ambient subset formulation.
- [Riesz–Fréchet–Kolmogorov relative compactness criterion in $\ell^p$](../../banach-spaces/sequence-spaces/compactness-in-p/is-compact-closure-iff-bounded-and-unifo.md): use compact closure of the coefficient image at $p=2$.
- [Tail norm identity for $\ell^2$ truncation](../../function-spaces/rellich-kondrachov-theorem/norm-sub-lp-trunc-sq-eq.md): coordinate $k$ is $\langle e_{k+1},x\rangle$ for $k\ge0$, so truncating to $k<N$ leaves exactly the terms with $n>N$.
- [Uniform vanishing of tails](../../banach-spaces/sequence-spaces/compactness-in-p/uniform-tail-vanishing.md): the norm threshold $\delta>0$ corresponds to squared-tail threshold $\delta^2$.
- [Tails shrink as the truncation length grows](../../banach-spaces/sequence-spaces/compactness-in-p/norm-sub-lp-trunc-mono.md): increase a zero cutoff to one if needed.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), Chapter 9, §9.4, Theorem 9.17(a), (9.13)–(9.15), pp. 228–229 (not read; unverified). For a sequence with no dense-span hypothesis the coefficient estimate here uses Bessel’s inequality, not Parseval equality.
- Mathlib, [finite Bessel bound, infinite bound and summability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L441-L475) and [`inner_sub_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L244-L245 "inner_sub_right").
- Mathlib, [`IsCompact.of_isClosed_subset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean#L105-L107 "IsCompact.of_isClosed_subset").

## Related topics

- [Precompactness from uniform coefficient tails in one orthonormal basis](precompactness-from-one-basis.md)
- [Fourier coefficients along an orthonormal sequence tend to $0$](../weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md): decay of individual coefficients for a fixed vector.
- [Orthogonal vectors summing to a unit vector](../vector-identities-and-inequalities/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md): the finite orthogonal estimate behind Bessel’s inequality.
- [A subset of a uniform space is compact if and only if it is complete and totally bounded](../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md): an alternative route through total boundedness.
