# Convolution of distributions supported on the same side

Let $S$ and $T$ be distributions on $\mathbb R$. If both supports are bounded below, their distributional convolution $S*T$ is well defined, even if neither support is compact. The same conclusion holds if both supports are bounded above. The bounds for the two distributions need not coincide: in each case one can choose a common containing half-line.

## Depends on

- [Vector-valued integrals and distributions on Lie groups](../../RepresentationTheory/lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md): on the additive group $\mathbb R$, a distribution is a continuous linear functional on $C_c^\infty(\mathbb R)$. Its support is the complement of the largest open set on which it vanishes. The compact-support convolution on the linked page uses group multiplication, here addition.

## Proof depends on

- [Tensor product of distributions](oscillatory-integrals-and-kernels/tensor-product-of-distributions.md): form $S\otimes T$ on the plane. Its support is contained in $\operatorname{supp}S\times\operatorname{supp}T$: on a rectangle where one factor vanishes, its iterated pairing vanishes.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../Topology/metric-spaces/heine-borel.md): over any compact set of possible sums, a common lower bound bounds both summands above as well; with a common upper bound the inequalities reverse. The resulting closed subset of the support product is compact.
- [Pushforward and Schwartz kernel wavefront calculus](wavefront-sets/pushforward-and-kernel-wavefront-calculus.md): use only the proper-pushforward clause: addition is proper on the tensor-product support under either one-sided hypothesis, and pushing forward by addition defines the convolution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=349), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.2.4, Remark 11.2.4(b), printed p. 339, following Definition 11.2.6 on p. 338. The one-dimensional support criterion is stated in the remark, not posed in the neighboring exercise. For distributional support see §11.2.1, Definition 11.2.2, p. 335.
- Pinned Mathlib defines [vanishing on tests and distributional support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Support.lean#L52-L93); these are notions, not a formalization of this convolution criterion.
