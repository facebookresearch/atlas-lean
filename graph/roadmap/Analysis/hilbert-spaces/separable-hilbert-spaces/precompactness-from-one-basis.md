# Precompactness from uniform coefficient tails in one orthonormal basis

Let $H$ be an infinite-dimensional separable Hilbert space over $\mathbb R$ or $\mathbb C$, with inner product linear in the second variable. A set $E\subseteq H$ is precompact if its norm closure is compact.

Suppose there is a real number $M$ with $\|x\|\le M$ for all $x\in E$. Assume there exists a sequence $(e_n)_{n\ge1}$ with $\langle e_m,e_n\rangle=\delta_{mn}$ whose linear span is dense in $H$, such that for every $\varepsilon>0$ there is an integer $N\ge1$ satisfying

$$
\sum_{n>N}|\langle e_n,x\rangle|^2<\varepsilon\qquad\text{for all }x\in E.
$$

Then $E$ is precompact.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md): no finite set spans $H$.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): use the norm topology.
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md): the chosen sequence has dense linear span.

## Proof depends on

- [The Hilbert basis built from a dense orthonormal family retains its vectors](../orthogonal-systems-and-general-orthogonal-series/vectors-of-the-basis-from-a-dense-orthonormal-family.md): construct the basis from the given family $k\mapsto e_{k+1}$.
- [Coordinates of a vector in a Hilbert basis](../orthogonal-systems-and-general-orthogonal-series/coordinates-in-a-hilbert-basis.md): the resulting isometry sends $x$ to the sequence in the tail condition.
- [Semilinear isometric equivalences preserve norms](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/norm-riemannian-gradient.md): the bound $M$ also bounds the image. Use `isBounded_iff_forall_norm_le` for metric boundedness.
- [Tail norm identity for $\ell^2$ truncation](../../function-spaces/rellich-kondrachov-theorem/norm-sub-lp-trunc-sq-eq.md): coordinate $k$ is $\langle e_{k+1},x\rangle$ for $k\ge0$, so truncating to $k<N$ leaves exactly the terms with $n>N$.
- [Uniform vanishing of tails](../../banach-spaces/sequence-spaces/compactness-in-p/uniform-tail-vanishing.md): the norm threshold $\delta>0$ corresponds to squared-tail threshold $\delta^2$.
- [Riesz–Fréchet–Kolmogorov relative compactness criterion in $\ell^p$](../../banach-spaces/sequence-spaces/compactness-in-p/is-compact-closure-iff-bounded-and-unifo.md): apply the sufficient direction at $p=2$ to the coefficient image.
- `LinearIsometryEquiv.continuous` and `LinearIsometryEquiv.symm_apply_apply` for the inverse map taking the compact closure of the image back to a compact set containing $E$.
- [The image of a compact subset under a map continuous on it](../../../Topology/compactness/compact-subsets/image-of-compact-subset.md)
- [A compact subset of a Hausdorff space is closed](../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [A closed subset of a compact space is compact](../../../Topology/compactness/closed-subset-compact.md): apply this in the compact image, using `IsCompact.of_isClosed_subset` for the ambient subset formulation.

## Sources

- Mishko Mitkovski, Cody B. Stockdale, Nathan A. Wagner and Brett D. Wick, [*Riesz–Kolmogorov Type Compactness Criteria in Function Spaces with Applications*](https://par.nsf.gov/servlets/purl/10406301#page=4), *Complex Analysis and Operator Theory* 17 (2023), article 40, Theorem 1.2, p. 4 (proof on pp. 15–16). Use the orthonormal basis as a Parseval frame on the positive integers with counting measure and the finite sets $\{1,\ldots,N\}$.
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), Chapter 9, §9.4, Theorem 9.17(b), (9.13), pp. 228–230 (not read; unverified).
- Mathlib, [`isBounded_iff_forall_norm_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Bounded.lean#L72-L74 "isBounded_iff_forall_norm_le"), [`LinearIsometryEquiv.continuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/LinearIsometry.lean#L609-L610 "LinearIsometryEquiv.continuous") and [`LinearIsometryEquiv.symm_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/LinearIsometry.lean#L671-L672 "LinearIsometryEquiv.symm_apply_apply").
- Mathlib, [`IsCompact.of_isClosed_subset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean#L105-L107 "IsCompact.of_isClosed_subset").

## Related topics

- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](separable-hilbert-iso-l2.md): the test uses the coordinates of the specified basis.
