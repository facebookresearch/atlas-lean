# Conditional expectation of Bochner integrable functions

Let \(\mu\) be a measure on \((\alpha,\Sigma)\), let \(A_0\subseteq\Sigma\) be a sub-\(\sigma\)-algebra for which the restriction of \(\mu\) to \(A_0\) is \(\sigma\)-finite, and let \(E\) be a real normed space with \(L^1(\mu;E)\) complete. Bochner conditional expectation is the continuous real-linear operator from \(L^1(\mu;E)\) to itself obtained by extending the action on integrable simple functions: \(\sum_i\mathbf{1}_{A_i}x_i\) is sent to \(\sum_i P^{(2)}_{A_0}(\mathbf{1}_{A_i})\,x_i\), where each \(A_i\) is measurable of finite measure and \(P^{(2)}_{A_0}\) is the scalar \(L^2(\mu)\) conditional expectation. The outputs are \(L^1\) classes.

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §1.1 equations(1.2)–(1.5)
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.condExpL1CLM](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondexpL1.lean#L321).
