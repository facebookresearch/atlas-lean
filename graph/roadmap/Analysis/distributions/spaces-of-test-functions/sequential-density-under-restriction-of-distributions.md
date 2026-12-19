# Sequential density under restriction of distributions

On $\mathbb R^d$ let $\mathcal E=C^\infty$, let $\mathcal S$ be the Schwartz space, and let $\mathcal D=C_c^\infty$. Give each continuous dual the convergence of evaluations on every test in its own test space. Restriction of functionals identifies

$$\mathcal E'\ \subseteq\ \mathcal S'\ \subseteq\ \mathcal D'.$$

Each inclusion preserves convergent sequences and has sequentially dense image. In particular, every tempered distribution is a limit of compactly supported distributions when tested against each Schwartz function, and every distribution is a limit of tempered distributions when tested against each compactly supported smooth function. Neither limit is asserted to be uniform over all tests.

## Depends on

- [Convergence of test functions](convergence-of-test-functions.md): in $\mathcal D$ a convergent sequence has common compact support and uniform convergence of every derivative. On such a compact set the polynomial weights for Schwartz seminorms are bounded.
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md): $\mathcal E^{\prime}$ is identified with the compactly supported distributions by extension to all smooth tests; its evaluations depend only on the test near the support.
- [Schwartz functions and their seminorm topology](../tempered-distributions/definitions-and-examples/schwartz-space.md): the test space $\mathcal S$ and the seminorms in which its sequences converge.
- [Tempered distribution](../tempered-distributions/definitions-and-examples/tempered-distribution.md): $\mathcal S'$ is the space of continuous linear functionals on $\mathcal S$.

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): choose a compactly supported smooth cutoff equal to one on the closed unit ball, and dilate it so that it equals one on larger and larger balls. For compactly supported tests this multiplication is eventually the identity; for Schwartz tests it converges in the Schwartz topology.

## Expansion

Attach the test-space facts used with the dilated cutoffs $\chi_n=\chi(\cdot/n)$: multiplication by a fixed compactly supported smooth function is continuous from $\mathcal E$ into the test functions supported in a fixed compact set; $\chi_n\varphi\to\varphi$ in every Schwartz seminorm for each Schwartz $\varphi$; and the density of $\mathcal D$ in $\mathcal S$ and in $\mathcal E$ (Theorem 11.1.1, (11.1.3), p. 331), which makes the restriction maps injective.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=342), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.1.1–§11.1.2, Theorem 11.1.1 and (11.1.3), p. 331; Theorem 11.1.2, (11.1.4), Definition 11.1.4 and Remark 11.1.2(a)–(b), p. 332.
- Pinned Mathlib: [tempered distributions with the pointwise topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L50-L57) and [convergence of dilated cutoffs on Schwartz tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean#L94-L106). These support the test-space and cutoff steps, not the entire dual density statement.
