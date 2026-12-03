# Variance of the efficient influence function for the average treatment effect

In the setting of [treatment effects under unconfoundedness](treatment-effects-under-unconfoundedness-and-weighting-estimators.md), assume overlap, and assume (CU) for $U = Y(t)$ and $U = Y(t)^2$, $t = 0, 1$, together with the same identity for $1 - T$ in place of $T$ (which follows by subtraction from $E[U \mid X] = E[U T \mid X] + E[U (1 - T) \mid X]$). Put

$$
\psi = \frac{Y T}{p^*(X)} - \frac{Y (1 - T)}{1 - p^*(X)} - \tau^*, \qquad \alpha = -\Bigl( \frac{\mu_1(X)}{p^*(X)} + \frac{\mu_0(X)}{1 - p^*(X)} \Bigr) (T - p^*(X)).
$$

**Theorem.**

$$
E\bigl[(\psi + \alpha)^2\bigr] = E\Bigl[ (\tau(X) - \tau^*)^2 + \frac{\sigma_1^2(X)}{p^*(X)} + \frac{\sigma_0^2(X)}{1 - p^*(X)} \Bigr].
$$

**Proof.** *Rewriting.* Since $Y T = Y(1) T$ and $Y (1 - T) = Y(0)(1 - T)$, and since $T - p^* = (1 - p^*) - (1 - T)$, direct expansion gives

$$
\psi + \alpha = A + B + C, \qquad A = \frac{(Y(1) - \mu_1(X)) T}{p^*(X)}, \quad B = -\frac{(Y(0) - \mu_0(X))(1 - T)}{1 - p^*(X)}, \quad C = \tau(X) - \tau^*.
$$

Every term is square-integrable. By overlap, $1/p^*$ and $1/(1 - p^*)$ are bounded. Moreover $E[\mu_t(X)^2] \le E[Y(t)^2]$ by the conditional Jensen inequality, which here follows from $E[(Y(t) - \mu_t(X))^2 \mid X] \ge 0$.

*Conditional moments.* Let $R_t = Y(t) - \mu_t(X)$. Taking out what is known and (CU) give

$$
E[R_1 T \mid X] = E[Y(1) T \mid X] - \mu_1(X) p^*(X) = 0
$$

and

$$
E[R_1^2 T \mid X] = E[Y(1)^2 T \mid X] - 2\mu_1(X) E[Y(1) T \mid X] + \mu_1(X)^2 p^*(X) = \sigma_1^2(X)\, p^*(X),
$$

and likewise $E[R_0 (1 - T) \mid X] = 0$ and $E[R_0^2 (1 - T) \mid X] = \sigma_0^2(X)(1 - p^*(X))$, using $\sigma_t^2(X) = E[Y(t)^2 \mid X] - \mu_t(X)^2$.

*Expansion of the square.*

- $AB = 0$ because $T(1 - T) = 0$.
- Taking out the bounded or integrable $X$-measurable factors, $E[AC] = E\{C\, E[R_1 T \mid X] / p^*(X)\} = 0$, and likewise $E[BC] = 0$.
- $E[A^2] = E\{E[R_1^2 T \mid X] / p^*(X)^2\} = E[\sigma_1^2(X)/p^*(X)]$, and $E[B^2] = E[\sigma_0^2(X)/(1 - p^*(X))]$.

Adding $E[C^2]$ gives the claim.

The source states this equality in its Theorem 1(ii) as two expressions for the asymptotic variance $V$, and refers to its Appendix B, which was not read, for the derivation; the proof above is written out here. The source's Theorem 1(iii) identifies $V$ as the semiparametric efficiency bound of Hahn (1998).

## Depends on

- [Treatment effects under unconfoundedness and weighting estimators](treatment-effects-under-unconfoundedness-and-weighting-estimators.md)

## Proof depends on

- [Taking out what is known](../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md): $E[f(X) V \mid X] = f(X) E[V \mid X]$ when $f(X) V$ and $V$ are integrable.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): $E\{E[V \mid X]\} = E[V]$.

## Sources

- K. Hirano, G. W. Imbens and G. Ridder, "Efficient estimation of average treatment effects using the estimated propensity score", *Econometrica* 71(4):1161–1189, 2003, <https://doi.org/10.1111/1468-0262.00442>: Section 4.1, Theorem 1(ii), equation (12) and the asymptotically linear representation preceding (13).
