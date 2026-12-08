# Comonotonic improvement of an allocation in the convex order

Let `$(\Omega, \mathcal F, P)$` be a nonatomic probability space, meaning that every `$A \in \mathcal F$` with `$P(A) > 0$` contains a `$B \in \mathcal F$` with `$0 < P(B) < P(A)$`, and let `$L^2_+$` be the set of almost everywhere strongly measurable real random variables that are nonnegative almost everywhere and have finite second moment. For `$Y, Z \in L^2_+$` write `$Y \preceq_{\mathrm{cx}} Z$` if `$E[Y] = E[Z]$` and `$E[(Y - d)_+] \le E[(Z - d)_+]$` for every `$d \ge 0$`. Let `$n$` be a nonnegative integer, allowing an empty vector and an empty sum when `$n = 0$`. A random vector `$(Y_1, \dots, Y_n)$` with distribution functions `$F_{Y_1}, \dots, F_{Y_n}$` is comonotonic if it has the same joint distribution as `$(F_{Y_1}^{-1}(U), \dots, F_{Y_n}^{-1}(U))$` for a random variable `$U$` on the same probability space uniformly distributed on `$(0, 1)$`, where `$F^{-1}(p) = \inf\{x \in \mathbb R : F(x) \ge p\}$` for `$p \in (0, 1)$`; values outside this interval are irrelevant to the joint distribution. Let `$S \in L^2_+$`, and call `$(X_1, \dots, X_n)$` with `$X_i \in L^2_+$` and `$\sum_{i=1}^n X_i = S$` almost everywhere an allocation of `$S$`. Then for every allocation `$(X_1, \dots, X_n)$` of `$S$` there is a comonotonic allocation `$(Y_1, \dots, Y_n)$` of `$S$` with

$$Y_i \preceq_{\mathrm{cx}} X_i \qquad \text{for every } i \in \{1, \dots, n\}.$$

## Expansion

Statement prerequisites:

None. The statement uses only distribution functions and expectations.

Proof prerequisites:

No proof is written here yet.

## Sources

- M. Denuit, J. Dhaene, M. Ghossoub and C. Y. Robert, "Comonotonicity and Pareto optimality, with application to collaborative insurance", *Insurance: Mathematics and Economics* 120:1–16, 2025, <https://doi.org/10.1016/j.insmatheco.2024.11.001>, Section 2.1 (allocations, (2.1)), Definition 2.1 (convex order), Section 2.3, (2.2) and (2.4) (quantiles and comonotonicity), and Theorem 3.1.
