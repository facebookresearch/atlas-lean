# Convolution of distributions supported on the same side

Fix $\mathbb K=\mathbb R$ or $\mathbb C$, and let $S$ and $T$ be $\mathbb K$-valued distributions on $\mathbb R$ whose supports are both bounded below, say $\operatorname{supp}S\subseteq[a,\infty)$ and $\operatorname{supp}T\subseteq[b,\infty)$; the bounds $a$ and $b$ need not coincide, and neither support need be compact. Then for every $\varphi\in C_c^\infty(\mathbb R)$ the set $(\operatorname{supp}S\times\operatorname{supp}T)\cap\{(x,y):x+y\in\operatorname{supp}\varphi\}$ is compact. Put $(S\ast T)(\varphi)=\langle S\otimes T,\ \chi(x,y)\,\varphi(x+y)\rangle$ for any $\chi\in C_c^\infty(\mathbb R^2)$ equal to $1$ on a neighbourhood of that set. The value does not depend on $\chi$, and $S\ast T$ is a distribution on $\mathbb R$. The same holds when both supports are bounded above.

## Depends on

- [Convergence of test functions](spaces-of-test-functions/convergence-of-test-functions.md): the test space $C_c^\infty(\mathbb R)$ and its topology; a distribution is a continuous linear functional on it.
- [Complex Distribution](../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md): the complex-valued case.
- [Compactly supported distributions and finite order](oscillatory-integrals-and-kernels/compactly-supported-distributions.md): the distributional support of $S$ and $T$.
- [Tensor product of distributions](oscillatory-integrals-and-kernels/tensor-product-of-distributions.md): $S\ast T$ is defined by pairing $S\otimes T$ on the plane.

## Proof depends on

- [Tensor product of distributions](oscillatory-integrals-and-kernels/tensor-product-of-distributions.md): form $S\otimes T$ on the plane. Its support is contained in $\operatorname{supp}S\times\operatorname{supp}T$: on a rectangle where one factor vanishes, its iterated pairing vanishes.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../Topology/metric-spaces/heine-borel.md): over any compact set of possible sums, a common lower bound bounds both summands above as well; with a common upper bound the inequalities reverse. The resulting closed subset of the support product is compact.
- [Pushforward and Schwartz kernel wavefront calculus](wavefront-sets/pushforward-and-kernel-wavefront-calculus.md): use only the proper-pushforward clause: addition is proper on the tensor-product support under either one-sided hypothesis, and pushing forward by addition defines the convolution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=349), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.2.4, Remark 11.2.4(b), printed p. 339, following Definition 11.2.6 on p. 338. The one-dimensional support criterion is stated in the remark, not posed in the neighboring exercise. For distributional support see §11.2.1, Definition 11.2.2, p. 335.
- Pinned Mathlib defines [vanishing on tests and distributional support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Support.lean#L52-L93); these are notions, not a formalization of this convolution criterion.
