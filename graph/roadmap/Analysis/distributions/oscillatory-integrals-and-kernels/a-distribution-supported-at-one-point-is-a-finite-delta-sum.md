# A distribution supported at one point is a finite sum of Dirac derivatives

Let $T$ be a complex distribution on $\mathbb R^d$, $d\ge1$, whose support is the singleton $\{a\}$. There are a nonnegative integer $m$ and complex constants $c_\alpha$ for the multi-indices of order at most $m$ such that

$$T=\sum_{|\alpha|\le m} c_\alpha\,\partial^\alpha\delta_a.$$

Here $\delta_a(\varphi)=\varphi(a)$, and its derivative of order $\alpha$ acts on a test function by $(-1)^{|\alpha|}\partial^\alpha\varphi(a)$. The bound $m$ belongs to the distribution and does not depend on the test function.

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md): the tests are smooth compactly supported functions, and the support hypothesis means that $T$ vanishes on tests supported away from $a$.
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md): iterate the first-order duality rule in the coordinate directions. For complex tests the rule is applied complex-linearly.
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md): the multi-index specifies how many differentiations are taken in each coordinate.

## Proof depends on

- [Compactly supported distributions and finite order](compactly-supported-distributions.md): the singleton is compact, so on a fixed compact neighborhood of it, $T$ is bounded by the suprema of derivatives through some finite order $m$. Multiplication of a test by a cutoff identically one near $a$ does not change its pairing.
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): choose a smooth compactly supported cutoff $\chi$ equal to one near the origin. Its translates and dilations $\chi((x-a)/\varepsilon)$ localize a test to a ball of radius $O(\varepsilon)$ around $a$.
- [Taylor's theorem with little-o remainder in several variables](../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-is-little-o-multivariable.md): if all derivatives through order $m$ of $h$ vanish at $a$, then each $\partial^\beta h$, $|\beta|\le m$, is $o(|x-a|^{m-|\beta|})$. This absorbs the powers $\varepsilon^{-j}$ from differentiating the cutoff: every derivative of the localized $h$ through order $m$ tends uniformly to zero. Hence $T(h)=0$. Subtracting the Taylor polynomial times a fixed cutoff shows $T$ depends only on the finitely many derivatives at $a$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=346), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.2.1, Remark 11.2.1, p. 336. The remark **states** the converse classification; the preceding Exercise 11.2.1(c) concerns the support of the delta and its derivatives, not the proof of the classification. See also §11.1.2, Example 11.1.1, p. 332, and §11.1.3, Definition 11.1.8, p. 334. The cutoff and Taylor argument is an independent verification.
- Pinned mathlib4: [`Distribution.delta` and `Distribution.delta_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Distribution.lean#L197-L209) for evaluation on real test functions. These declarations do not assert the finite-sum classification.
