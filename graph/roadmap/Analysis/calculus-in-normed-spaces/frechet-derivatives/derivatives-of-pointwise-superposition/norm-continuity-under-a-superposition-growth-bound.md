# Norm continuity under a superposition growth bound

Let $\Omega\subseteq\mathbb R^n$ be bounded and Lebesgue measurable, and $1\le p,q<\infty$. Suppose $\varphi:\mathbb R\to\mathbb R$ is continuous and, for some $a,b>0$,

$$ |\varphi(s)|\le a+b|s|^{p/q}\qquad(s\in\mathbb R). $$

Then $N_\varphi u=\varphi\circ u$ defines a map $L^p(\Omega)\to L^q(\Omega)$ taking norm-bounded sets to norm-bounded sets. It is also norm continuous: $\|u_j-u\|_p\to0$ implies $\|N_\varphi u_j-N_\varphi u\|_q\to0$.

## Depends on

- [Pointwise superposition on real Lebesgue spaces](pointwise-superposition-on-real-lebesgue-spaces.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): the growth bound and finite volume give $\|N_\varphi u\|_q\le a|\Omega|^{1/q}+b\|u\|_p^{p/q}$. In a norm-convergent sequence, any subsequence has a further subsequence with $\sum_j\|u_j-u\|_p<\infty$.
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): the partial sums of $\sum_j |u_j-u|$ on that further subsequence have uniformly bounded $L^p$ norm by the triangle inequality. Their sum is in $L^p$, dominates the errors and is finite almost everywhere, so the errors tend to zero almost everywhere.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): adding $|u|$ to that sum gives an $L^p$ majorant for the inputs. The growth bound then dominates $|\varphi(u_j)-\varphi(u)|^q$ by an integrable function; continuity gives pointwise convergence to zero. This proves norm convergence along a further subsequence of every subsequence.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=14), §13.3, Example 13.13, (13.18) on printed p. 391 and the boundedness and continuity assertions on p. 392.
- [Equal-exponent Lipschitz composition in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L781-L802) requires a globally Lipschitz function vanishing at zero.
