# Main testable implication of the IVQR model

**Theorem.** Suppose conditions A1–A5 of the [IVQR model](ivqr-model.md) hold. Then for every $\tau \in (0, 1)$, almost surely,

$$
P[\,Y \le q(D, X, \tau) \mid X, Z\,] = P[\,Y < q(D, X, \tau) \mid X, Z\,] = \tau,
$$

and $U_D \sim U(0, 1)$ conditional on $(Z, X)$.

Under rank invariance the argument is direct: with $U_0 = U_1 = U$, strict monotonicity in A1 makes the event $\{Y \le q(D, X, \tau)\}$ equal to $\{U \le \tau\}$, whose conditional probability given $(X, Z)$ is $\tau$ by A2. The conditional moment restriction identifies the quantile treatment response through the instrument and is the basis of instrumental quantile regression estimators.

## Depends on

- [The instrumental quantile treatment effects model](ivqr-model.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md): under rank similarity the source's proof (Appendix A) conditions on $V$ given $Z = z$, uses that $D = \delta(z, X, V)$ is fixed given $(X, Z, V)$ and that, by A4(b), $U_{\delta(z, v)}$ then has the law of $U_0$, and integrates back over $V$; A2 gives the value $\tau$.

The event identity $\{q(D, X, U_D) \le q(D, X, \tau)\} = \{U_D \le \tau\}$ follows from strict monotonicity in A1, and the statement with $<$ follows in the same way because the uniform law has no atoms.

## Sources

- V. Chernozhukov and C. Hansen, "An IV model of quantile treatment effects", *Econometrica* 73(1):245–261, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00570.x>: Section 2.2, Theorem 1 with equations (2.6)–(2.7), proved in Appendix A.
