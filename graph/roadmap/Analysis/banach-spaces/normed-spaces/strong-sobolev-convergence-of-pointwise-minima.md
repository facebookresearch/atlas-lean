# Strong Sobolev convergence of pointwise minima

Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p<\infty$. Suppose the real Sobolev functions $u_i$ and $v_i$ converge in $W^{1,p}(\Omega)$ to $u$ and $v$, respectively. Form their pointwise minima $w_i(x)=\min\{u_i(x),v_i(x)\}$ and $w(x)=\min\{u(x),v(x)\}$, using representatives up to Lebesgue-almost-everywhere equality. Then

$$
w_i\longrightarrow w\quad\text{in }W^{1,p}(\Omega).
$$

Thus $\|w_i-w\|_{L^p(\Omega)}\to0$ and $\|D_jw_i-D_jw\|_{L^p(\Omega)}\to0$ for every first weak partial derivative $D_j$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak partial derivative on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): separates the errors from the two varying inputs.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): controls terms supported on changing order regions when they admit a fixed integrable majorant, as on p. 35.

## Expansion

Attach the order-region gradient formula, including agreement on the coincidence set (Remark 2.4(3), p. 31), and justify passage from any subsequence to a further subsequence with convergent gradients in $L^p$, which gives whole-sequence convergence in Theorem 2.6 (pp. 32–35).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.2, Theorem 2.6, p. 32; proof, pp. 32–35](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=35). The statement is for Sobolev inputs. The proof starts with smooth approximants, passes to subsequences, and uses Remark 2.4(3), p. 31, and the varying-majorant Theorem 2.5, p. 32. The latter theorem is stated there; its proof is posed as an exercise. The fixed-majorant argument for arbitrary inputs in the PR description is a separate verification.
- Pinned Mathlib gives [convergence in measure from convergence in the nonzero-exponent $L^p$ seminorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L449-L451) and [an almost-everywhere convergent subsequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L268-L271). Applying the extraction successively to the two sequences of values gives one common further subsequence; these results do not assert convergence of weak gradients of minima.
