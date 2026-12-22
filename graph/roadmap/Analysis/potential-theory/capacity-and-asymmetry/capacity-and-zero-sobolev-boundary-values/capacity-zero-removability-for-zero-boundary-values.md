# Capacity-zero removability for zero boundary values

Fix $1<p<\infty$ and an open $\Omega\subseteq\mathbb R^n$. Let $E\subseteq\Omega$ be Lebesgue-null and relatively closed in $\Omega$, so $E=F\cap\Omega$ for some closed $F\subseteq\mathbb R^n$. Then

$$
W^{1,p}_0(\Omega\setminus E)=W^{1,p}_0(\Omega)
\quad\Longleftrightarrow\quad \operatorname{Cap}_p(E)=0.
$$

The equality compares the zero-boundary spaces under restriction: every member of $W^{1,p}_0(\Omega)$ must be approximable in the Sobolev norm by smooth functions compactly supported in $\Omega\setminus E$, viewed by zero extension in $\Omega$. Values on $E$ itself do not distinguish Lebesgue-almost-everywhere classes.

For $A\subseteq\mathbb R^n$, $\operatorname{Cap}_p(A)$ is the infimum of the full energies

$$
\int_{\mathbb R^n}\bigl(|w|^p+|\nabla w|^p\bigr)\,dx
$$

of real $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The weak gradient has Euclidean length, and the infimum is $+\infty$ if there are no such functions.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Meyers–Serrin theorem (H = W)](../../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): smooth approximation followed by a compactly supported cutoff gives test functions on the smaller open set in Lemma 1.27.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for each fixed smooth approximant the gradient term multiplied by the bounded capacitary cutoffs tends to zero along an almost-everywhere convergent subsequence.
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): once the outer-measure property of capacity is available, the exhaustion combines its null pieces.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): distance to the complement of the larger exhaustion set gives the Lipschitz cutoff used to test the capacity of the smaller interior piece.
- [Small bounded cutoffs in a fixed Sobolev gradient term](small-bounded-cutoffs-in-a-fixed-sobolev-gradient-term.md)
- [Compact interior support gives zero Sobolev boundary values](../../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/compact-interior-support-gives-zero-boundary-values.md)

## Expansion


The fixed-gradient estimate supplies an almost-everywhere convergent subsequence and controls the term in which a bounded cutoff multiplies the gradient of a fixed smooth test function. Use Remark 4.2 to choose the admissible cutoffs, then control the other product terms and apply the compact-interior support lemma on $\Omega\setminus E$. For the converse, use distance cutoffs on an interior exhaustion and combine the resulting capacity-zero pieces by countable subadditivity.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, paragraph before Theorem 4.38, the theorem and its proof, pp. 118–119](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=121); [§1.9, Definition 1.23, p. 21](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=24), [§1.9, Lemma 1.27, p. 23](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=26), and [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95). For bounded admissible cutoffs and the outer-measure property see Remark 4.2, p. 93, and Theorem 4.4, pp. 94–95.
- Pinned Mathlib supplies the passage from [convergence in the $L^p$ seminorm to convergence in measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L449-L451) and [extraction of an almost-everywhere convergent subsequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L268-L271); these are inputs to the cutoff estimate, not a formalization of capacity removability.
