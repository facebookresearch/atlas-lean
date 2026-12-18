# Nonnegativity on a triangular Newton polygon

Consider the two-variable case $n=2$. Let $\alpha_0=(0,0)$, $\alpha_1$ and $\alpha_2$ be the vertices of a nondegenerate triangle $\Delta$, with both coordinates of every vertex nonnegative even integers. Let $y$ be a lattice point strictly inside $\Delta$. Its barycentric coordinates $\lambda_0,\lambda_1,\lambda_2$ are positive and satisfy

$$
y=\sum_{j=0}^{2}\lambda_j\alpha_j,\qquad \sum_{j=0}^{2}\lambda_j=1.
$$

Write $X^u=X_1^{u_1}X_2^{u_2}$ for an exponent vector $u$. Choose $b_0,b_1,b_2>0$ and $c\in\mathbb R\setminus\{0\}$. For the polynomial with Newton polygon $\Delta$, put

$$
f(X)=\sum_{j=0}^{2} b_j X^{\alpha_j}+cX^y,\qquad
\Theta_f=\prod_{j=0}^{2}\left(\frac{b_j}{\lambda_j}\right)^{\lambda_j}.
$$

Then $f(X)\ge0$ for every $X\in\mathbb R^2$ if and only if the condition for $y$ below holds:

- If at least one coordinate of $y$ is odd, then $|c|\le\Theta_f$.
- If both coordinates of $y$ are even, then $c\ge-\Theta_f$.

## Depends on

- [Newton support](newton-support.md), [Newton polygon](newton-polygon.md) and [Interior of the Newton polygon](newton-polygon-interior.md) describe the four exponents in (1.1): three triangle vertices and an interior lattice point (v3, p. 1).
- Iliman–de Wolff, (1.3) (v3, p. 2), uses the unique barycentric weights of the interior point and the [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md) on the positive ratios $b_j/\lambda_j$.

## Proof depends on


- The positive rescaling in §3.2 (v3, p. 9) sets the constant coefficient to $\lambda_0$; [Real power of a product](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/mul-rpow.md) and $\sum_j\lambda_j=1$ give the same scaling factor for $c$ and $\Theta_f$.
- In the proof of Theorem 3.8 (v3, p. 13), changing coordinate signs preserves every vertex monomial and can reverse the interior monomial precisely when an exponent of $y$ is odd.
- Proposition 3.4 and the proof of Theorem 3.8 (v3, pp. 11–14) use the attained minimum at $c=-\Theta_f$ on the positive orthant and compare the polynomial there as $c$ varies.
- [Positive scaling normalizes a triangular circuit polynomial](triangular-circuit-positive-scaling.md)
- [Sign reduction for a triangular circuit polynomial](triangular-circuit-orthant-reduction.md)
- [A positive zero at the negative circuit number](triangular-circuit-threshold-zero.md)
- [Pointwise comparison with the threshold polynomial](triangular-circuit-coefficient-order.md)

## Expansion

Establish that the threshold zero is a global minimum of the normalized polynomial on the positive quadrant. The source uses the logarithmic standard form of Proposition 3.1, the unique minimum for a negative interior coefficient in Proposition 3.3, and the stationarity calculation in Proposition 3.4. Complete the two-dimensional interior-point criterion by applying the coefficient comparison at the threshold zero for necessity and throughout the positive quadrant for sufficiency. Transfer the bounds using sign reduction and positive scaling; when the interior exponent is even and its coefficient is nonnegative, nonnegativity follows term by term.

## Sources

- Sadik Iliman and Timo de Wolff, [*Amoebas, nonnegative polynomials and sums of squares supported on circuits*](https://doi.org/10.1186/s40687-016-0052-2), *Research in the Mathematical Sciences* **3** (2016), paper 9. Locators for [arXiv:1402.0462v3](https://arxiv.org/abs/1402.0462v3): (1.1), p. 1; (1.3) and Theorem 1.1(1)–(2), p. 2; normalization in §3.2, p. 9; Proposition 3.4, pp. 11–12; Theorem 3.8 and proof, pp. 13–14.
