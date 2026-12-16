# Lipshitz's diagonal theorem for multivariate D-finite power series

Over a field $K$ of characteristic $0$, the diagonal $\operatorname{diag}(F)(t) = \sum_{n \ge 0} [x_1^n \cdots x_m^n] F \cdot t^n$ of any multivariate D-finite formal power series $F \in K[[x_1, \dots, x_m]]$ is univariate D-finite.

Let $K$ be a field of characteristic $0$ and let $m \ge 2$. A multivariate formal power series $F(x_1, \dots, x_m) \in K[[x_1, \dots, x_m]]$ is **multivariate D-finite** if the $K(x_1, \dots, x_m)$-vector space spanned by all partial derivatives $\{\partial_1^{\alpha_1} \cdots \partial_m^{\alpha_m} F : \alpha \in \mathbb{N}^m\}$ inside the fraction field of $K[[x_1, \dots, x_m]]$ is finite-dimensional. Define its **complete diagonal** $\operatorname{diag}(F) \in K[[t]]$ by

$$
\operatorname{diag}(F)(t) = \sum_{n=0}^{\infty} \bigl([x_1^n \cdots x_m^n]\, F\bigr)\, t^n.
$$

**Lipshitz's Diagonal Theorem (1988):** If $F(x_1, \dots, x_m) \in K[[x_1, \dots, x_m]]$ is multivariate D-finite over $K$, then $\operatorname{diag}(F)(t) \in K[[t]]$ is univariate D-finite over $K$. More generally, any partial diagonal $\operatorname{diag}_{1, 2}(F)(t, x_3, \dots, x_m) = \sum_{n \ge 0} [x_1^n x_2^n] F \cdot t^n$ preserves multivariate D-finiteness.

In particular, setting $F(x, y) = f(x) g(y)$ recovers Hadamard-product closure of univariate D-finite series, and taking diagonals of multivariate rational functions $P(\mathbf{x})/Q(\mathbf{x})$ (with $Q(\mathbf{0}) \neq 0$) shows that binomial-sum generating functions such as the Apéry sequence are D-finite.

## Expansion

This frontier theorem should be expanded following Lipshitz (1988), Sections 1–2:

1. Define multivariate D-finite power series over $K[[x_1, \dots, x_m]]$ and establish the inductive reduction from complete $m$-variable diagonals to the two-variable diagonal $\operatorname{diag}_{1,2}(F)$ (Lemma 2.1).
2. Define the Laurent-series substitution $H(s, t, x_3, \dots, x_m) = s^{-1} F(s, t/s, x_3, \dots, x_m)$ and express $\operatorname{diag}_{1,2}(F)$ as the formal residue $[s^{-1}] H$ (equivalently $[s^0] F(s, t/s, x_3, \dots, x_m)$).
3. Prove the dimension-counting existence lemma for a $K[t, x_3, \dots, x_m]$-linear differential operator of the form $P(t, \mathbf{x}, \partial_t) - \partial_s Q$ annihilating $H = s^{-1} F(s, t/s, \mathbf{x})$ via monomial-count bounds on $K[t, s, s^{-1}]\langle \partial_t, \partial_s \rangle$.
4. Extract the formal residue $[s^{-1}]$ using $[s^{-1}](\partial_s G) = 0$ for every formal Laurent series $G$ in $s$ to conclude that $P(t, \mathbf{x}, \partial_t)$ annihilates $\operatorname{diag}_{1,2}(F)$.

## Depends on

- [D-finite formal power series](d-finite-formal-power-series.md)

## Proof depends on

- [D-finite formal power series](d-finite-formal-power-series.md)

## Sources

- L. Lipshitz, "The diagonal of a $D$-finite power series is $D$-finite," *J. Algebra* 113 (1988), 373–378 (Theorem 2.7), <https://doi.org/10.1016/0021-8693(88)90166-4>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Chapter 6 (§6.4, Exercise 6.62 and Notes), <https://doi.org/10.1017/CBO9780511609589>.
- L. Lipshitz, "D-finite power series," *J. Algebra* 122 (1989), 353–373, <https://doi.org/10.1016/0021-8693(89)90222-6>.
