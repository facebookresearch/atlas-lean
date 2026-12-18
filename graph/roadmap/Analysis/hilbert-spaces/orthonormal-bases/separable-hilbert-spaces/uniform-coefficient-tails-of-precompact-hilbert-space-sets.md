# Uniform coefficient tails of precompact Hilbert-space sets

Let $H$ be an infinite-dimensional separable Hilbert space and $E\subseteq H$. Say that $E$ is precompact when its norm closure is compact. For an orthonormal sequence $(e_n)_{n\ge1}$, meaning $\langle e_m,e_n\rangle=\delta_{mn}$, consider the condition

$$
\forall\varepsilon>0\quad\exists N\ge1\quad\forall x\in E,\qquad \sum_{n>N}|\langle e_n,x\rangle|^2<\varepsilon.
$$

If $E$ is precompact, this condition holds for **every orthonormal sequence**, whether or not its span is dense. Conversely, if $E$ is bounded in norm, it is enough for the condition to hold for **one orthonormal basis** (one orthonormal sequence with dense span) to conclude that $E$ is precompact.

## Depends on

- [Hilbert space](../../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Orthogonal vectors summing to a unit vector](../../orthogonality-and-projections/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md): for a finite index set $F$, the terms $\langle e_n,x\rangle e_n$ and the residual $x-\sum_{n\in F}\langle e_n,x\rangle e_n$ are pairwise orthogonal (inner product linear in the second variable). Normalize by $\|x\|$ when nonzero. Thus the sum of the squared coefficients on $F$ is at most $\|x\|^2$, so the coefficient sequence is square summable and its tail map into $\ell^2$ is contractive.
- [A subset of a uniform space is compact if and only if it is complete and totally bounded](../../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md): if uniform decay fails at $\varepsilon$, choose increasing cutoffs so that all previously chosen vectors have squared tail at most $\varepsilon/4$, then choose a new vector with squared tail at least $\varepsilon$. The reverse triangle inequality and contractivity separate it from every earlier vector by at least $\sqrt{\varepsilon}/2$, which rules out total boundedness.
- [Riesz–Fréchet–Kolmogorov relative compactness criterion in $\ell^p$](../../../banach-spaces/sequence-spaces/compactness-in-p/is-compact-closure-iff-bounded-and-unifo.md): there the boundedness and uniform decay hypotheses give compact closure; the squared truncation error is exactly the displayed tail.

## Expansion

Attach the coefficient isometry of the given orthonormal basis, using HilbertBasis.mk and HilbertBasis.repr_apply_apply (pinned Mathlib, Analysis/InnerProductSpace/l2Space.lean, lines 413–414, 538–550). An unspecified Hilbert-space isometry need not carry its truncations to these tails.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=14), §9.4, Theorem 9.17(a)–(b), (9.13)–(9.15), printed pp. 228–230.
- Pinned Mathlib: [Bessel’s finite bound and summability for an orthonormal family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L441-L475).

## Related topics

- [Fourier coefficients along an orthonormal sequence tend to $0$](../../weak-convergence/weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md): decay of individual coefficients of a fixed vector does not by itself give a uniform estimate on their squared tails.
