# Asymptotic conditional tail expectation allocation for regularly varying risks

Let `$X = (X_1, \dots, X_d)$` be a random vector on a probability space, with `$d \ge 1$`, measurable, integrable, almost surely nonnegative components and marginal distribution functions `$F_1, \dots, F_d$`, `$\bar F_1 = 1 - F_1$`, such that

$$H_F(x) = \lim_{t \to \infty} \frac{P(X_1 > t x_1, \dots, X_d > t x_d)}{\bar F_1(t)}$$

exists for all `$x \in [0, \infty]^d \setminus \{0\}$` and `$H_F$` is non-degenerate, meaning that `$H_F(x)>0$` for at least one such `$x$`. Let `$\mu$` be the measure on `$[0, \infty]^d \setminus \{0\}$` with `$\mu((x_1, \infty] \times \dots \times (x_d, \infty]) = H_F(x)$`.

Require also convergence on upper orthants with omitted coordinates: for every nonempty `$J \subseteq \{1,\dots,d\}$` and thresholds `$x_i \in (0,\infty]$` for `$i\in J$`,

$$
\lim_{t\to\infty}
\frac{P(X_i>t x_i\text{ for all }i\in J)}{\bar F_1(t)}
=
\mu\{y:y_i>x_i\text{ for all }i\in J\}.
$$

Assume `$\mu\{x:\sum_{i=1}^d x_i>r\}<\infty$` for every real `$r>0$`, and `$\mu\{x:\sum_{i=1}^d x_i>1\}>0$`.

Suppose `$\bar F_1$` is eventually positive and regularly varying with index `$-\alpha$`, `$\alpha > 1$`: `$\bar F_1(tx)/\bar F_1(t) \to x^{-\alpha}$` as `$t \to \infty$` for every `$x > 0$`. Let `$S_d = X_1 + \dots + X_d$` and `$\operatorname{VaR}_q[Y] = \inf\{y : P(Y \le y) \ge q\}$` for `$0<q<1$`; set it to zero outside that interval. Then for every `$1 \le k \le d$`, as `$q \uparrow 1$` through `$0<q<1$`,

$$
\frac{E[X_k \mid S_d > \operatorname{VaR}_q[S_d]]}
{\operatorname{VaR}_q[S_d]}
\longrightarrow C_k,
$$

and, whenever `$C_k\ne0$`,

$$E[X_k \mid S_d > \operatorname{VaR}_q[S_d]] \sim C_k\, \operatorname{VaR}_q[S_d],$$

where

$$C_k = \frac{\frac{1}{\alpha - 1}\, \mu(x : x_k > 1) + \int_0^1 \mu\bigl(x : x_k > z,\ \sum_{i=1}^d x_i > 1\bigr)\, dz}{\mu\bigl(x : \sum_{i=1}^d x_i > 1\bigr)}.$$

## Expansion

Statement prerequisites:

None. The statement uses only distribution functions and limits.

Proof prerequisites:

No proof is written here yet.

## Sources

- A. V. Asimit, E. Furman, Q. Tang and R. Vernic, "Asymptotics for risk capital allocations based on conditional tail expectation", *Insurance: Mathematics and Economics* 49(3):310–324, 2011, <https://doi.org/10.1016/j.insmatheco.2011.05.002>, Section 1 (VaR), Section 2.1, Assumption 2.1, (2.2)–(2.4) and Theorem 2.1.
