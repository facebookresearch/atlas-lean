# Quadratic and multiplier decomposition of squared excess risk

For squared-loss empirical risk over any subset $\mathcal{F} \subseteq L^2(P_X)$ and any reference predictor $f^* \in L^2(P_X)$, the empirical excess risk splits identically into a nonnegative quadratic process $Q_n(f)$ and a linear multiplier process $M_n(f)$, isolating lower-tail isometry from noise correlation.

Let $\mathcal{X}$ be a measurable space, $P$ any measure on $\mathcal{X} \times \mathbb{R}$, $\mathcal{F} \subseteq L^2(P_X)$ any set of predictors, and $f^* \in L^2(P_X)$ any reference predictor. For sample evaluation, use the fixed measurable representatives supplied by the coercion from $L^2(P_X)$ to functions. Write $\xi_i = f^*(X_i) - Y_i$. The squared loss is $\ell_f(x,y)=(f(x)-y)^2$.

For any $n \ge 1$, any sample space $\Omega$, and any family of maps $Z_i = (X_i, Y_i) : \Omega \to \mathcal{X} \times \mathbb{R}$ ($i = 1, \dots, n$), every $f \in \mathcal{F}$ and every outcome $\omega \in \Omega$ satisfy the algebraic identity
\[
\frac{1}{n} \sum_{i=1}^n \bigl((f(X_i(\omega)) - Y_i(\omega))^2 - (f^*(X_i(\omega)) - Y_i(\omega))^2\bigr) = Q_n(f) + M_n(f)
\]
and $Q_n(f) \ge 0$, where the **quadratic process** and **multiplier process** are
\[
Q_n(f) = \frac{1}{n} \sum_{i=1}^n \bigl(f(X_i(\omega)) - f^*(X_i(\omega))\bigr)^2, \qquad M_n(f) = \frac{2}{n} \sum_{i=1}^n \xi_i(\omega) \bigl(f(X_i(\omega)) - f^*(X_i(\omega))\bigr).
\]

No probability-measure, closedness, convexity, integrability, population-minimizer, or i.i.d. assumptions are required for this pointwise algebraic identity.

## Sources

- S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015), Article 21, 1–25, Section 3, Equation (3.1). <https://doi.org/10.1145/2699439>. The source frames the identity for the unique risk minimizer in a closed convex class on an i.i.d. sample; the pointwise algebraic statement for arbitrary predictors and samples is derived here.
