# Spectral laws from a norm-constrained residual curve

For a bounded operator $A:\mathcal H\to\mathcal K$ between complex Hilbert spaces and a unit datum $y\in\mathcal K$, observe the minimum **squared** residual at a **squared** norm budget:

$$F(p)=\min_{\|x\|^2\le p}\|Ax-y\|^2,\qquad p\ge0.$$

The curve determines exactly the scalar spectral probability $\mu$ of $T=AA^*$ at $y$. This concerns only squared singular values seen by the datum, not multiplicities on unseen summands or the singular vectors of $A$. Except for the constant curve $F\equiv1$, **any open interval of budgets on which the curve is nonconstant** suffices for uniqueness among all compactly supported probabilities on $[0,\infty)$.

## Depends on

- [Scalar spectral measure of a vector](../../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): $\mu$ is the probability with $\int f\,d\mu=\langle y,f(T)y\rangle$ for continuous real $f$ on $[0,\|A\|^2]$.

## Proof depends on

- [Tikhonov functional](tikhonov-functional.md): the penalized functional $\|Ax-y\|^2+\lambda\|x\|^2$ whose minimizers trace the curve.
- [Existence and uniqueness of the Tikhonov minimizer](exists-unique-tikhonov-minimizer.md): the minimizer $x_\lambda=A^*(T+\lambda I)^{-1}y$ for each $\lambda>0$.
- [Quadratic identity for the Tikhonov functional at a normal-equation solution](tikhonov-functional-add-of-normal-equati.md): constrained optimality of $x_\lambda$ at its own budget.
- [Compactly supported measures are determined by their moments](../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md): the final identification of $\mu$ from its moments.

## Related topics

- [Morozov's discrepancy principle for Tikhonov regularization](../../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/ill-posed-equations-and-spectral-regularization/morozov-discrepancy-principle-tikhonov.md): this forward result selects a penalty for a known operator and a specified residual tolerance. Here the operator is not given: the constrained optimum curve is the observation.

## Expansion

A good expansion links pages for:

- The budget and residual of the Tikhonov minimizer: $P(\lambda)=\int t(t+\lambda)^{-2}\,d\mu(t)$ and $R(\lambda)=\lambda^2\int(t+\lambda)^{-2}\,d\mu(t)$, with $F(P(\lambda))=R(\lambda)$ for $\lambda>0$.
- The limiting residual $\mu(\{0\})$ and the plateau of $F$ from the budget $\int_{(0,\infty)}t^{-1}\,d\mu$ onward.
- The slope identity $F'(p)=-\lambda$ at $p=P(\lambda)$, and the Stieltjes transform $\int(t+\lambda)^{-1}\,d\mu=(F(p)+\lambda p)/\lambda$.
- Identification of a compactly supported law from its Stieltjes transform on an open interval of positive parameters.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.33), printed pp. 104–105, for the spectral integral, its vector-state norm and expectation, adjoint and product rules. The main result is derived here.
