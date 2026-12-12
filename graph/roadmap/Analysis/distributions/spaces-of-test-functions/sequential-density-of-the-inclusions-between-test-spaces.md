# Sequential density of the inclusions between test spaces

On $\mathbb R^d$, $d\ge1$, consider complex-valued test functions in $\mathcal D=C_c^\infty$, $\mathcal S$ (the Schwartz space), and $\mathcal E=C^\infty$. The inclusions

$$\mathcal D\ \subseteq\ \mathcal S\ \subseteq\ \mathcal E$$

both preserve convergent sequences, and the image of each is sequentially dense in the next space. Thus every Schwartz function can be approximated by compactly supported smooth functions in **all Schwartz seminorms**, and every smooth function can be approximated by Schwartz functions with all derivatives converging uniformly on each compact set.

Here convergence in $\mathcal D$ requires one compact set containing all the supports and uniform convergence of every derivative. For $\mathcal S$ use the seminorms $p_{m,\alpha}(f)=\sup_x(1+|x|)^m|\partial^\alpha f(x)|$ for all nonnegative integers $m$ and multi-indices $\alpha$. A sequence approximating a noncompactly supported function need not have a common compact support: it converges in the target space, not in $\mathcal D$.

## Depends on

- [Convergence of test functions](convergence-of-test-functions.md): a common compact support bounds each polynomial weight, so convergence of compactly supported tests passes to every Schwartz seminorm.
- [Mixed Partial](mixed-partial.md): the orders in the convergence tests range over all mixed coordinate derivatives. The unweighted global seminorm for each derivative bounds its supremum on every compact set.

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): choose a smooth compactly supported $\chi$ equal to one on a neighborhood of the unit ball and put $f_n(x)=\chi(x/n)f(x)$. These approximants agree with $f$ on each fixed compact neighborhood for all sufficiently large $n$. For Schwartz $f$, each Leibniz term in $\partial^\alpha(f_n-f)$ is supported where $|x|\ge n$ and is bounded in weight $m$ by a constant times $(1+n)^{-1}\max_{\beta\le\alpha}p_{m+1,\beta}(f)$; hence the same cutoffs converge in $\mathcal S$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=341), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.1.1, Definitions 11.1.1–11.1.2, pp. 330–331 and Theorem 11.1.1, (11.1.3), p. 331. The theorem states the inclusions with preservation of sequential convergence and density for the two successive pairs. The cutoff estimates above verify those assertions.
- Pinned mathlib4: [`SchwartzMap` and its decay condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L72-L83); [`SchwartzMap.tendsto_smulLeftCLM_comp_smul` and `SchwartzMap.dense_hasCompactSupport`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean#L94-L114), for convergence of compact smooth cutoffs in Schwartz space and density there, not for all the test-space inclusions.
