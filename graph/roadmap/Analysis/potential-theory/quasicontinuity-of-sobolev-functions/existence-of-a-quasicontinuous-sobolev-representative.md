# Existence of a quasicontinuous Sobolev representative

For $1<p<\infty$, every real Sobolev class $u\in W^{1,p}(\mathbb R^n)$ has a $p$-quasicontinuous representative: there exists a $p$-quasicontinuous $v$ in that class with $u=v$ Lebesgue-almost everywhere on $\mathbb R^n$. Continuity is required on the complement of an open set of arbitrarily small $p$-capacity, not necessarily everywhere.

Use the inhomogeneous Sobolev capacity: $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The gradient has Euclidean length and an empty infimum is $+\infty$.

## Depends on

- [Sobolev quasicontinuity](sobolev-quasicontinuity.md): the good restriction is finite and continuous.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the admissible functions are real first-order Sobolev functions on all of Euclidean space.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the representative agrees with the original class outside a Lebesgue-null set.

## Proof depends on

- [Meyers–Serrin theorem (H = W)](../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): choose smooth Sobolev functions converging to the given class in the Sobolev norm.
- [Quasiuniformly convergent Sobolev subsequence](quasiuniformly-convergent-sobolev-subsequence.md): extract a further subsequence converging pointwise outside a capacity-zero set and uniformly outside open sets of arbitrarily small capacity. Define the limit arbitrarily on the exceptional set.
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md): on each complement the restricted approximants are real and continuous, so the uniform limit there is continuous.
- [Monotonicity of the integral almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): for any admissible $w$ and its open neighborhood $O\supseteq A$, $\mathbf1_O\le|w|^p$ almost everywhere.
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the integral of $\mathbf1_O$ is $|O|$, which bounds the outer measure of $A$ from above. Taking the infimum of the admissible energies gives $|A|^*\le\operatorname{cap}_p(A)$, so the two pointwise limits agree almost everywhere.
- [Sobolev norm convergence implies $L^p$ convergence](sobolev-norm-convergence-implies-lp-convergence.md): the continuous Sobolev approximants supplied by density converge in $L^p(\mathbb{R}^n)$ to the chosen representative of $u$.

## Expansion


The norm comparison gives convergence of the continuous Sobolev approximants in $L^p(\mathbb{R}^n)$. Attach the remaining measure-theoretic step: extract a subsequence converging Lebesgue-almost everywhere to the chosen representative of $u$ before applying Theorem 4.22 (Kinnunen, §4.3, proof of Corollary 4.25, printed p. 107).

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3, “Quasicontinuity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110), Department of Mathematics, Aalto University, 2026, Corollary 4.25 and proof, printed p. 107; measure domination is Lemma 4.9, p. 98. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
- Pinned Mathlib gives [convergence in measure from convergence in the $L^p$ seminorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L449-L451) for $p\ne0$, and [an almost-everywhere convergent subsequence from convergence in measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L268-L271). These justify the Lebesgue-a.e. extraction, not the Sobolev-capacity conclusion.
