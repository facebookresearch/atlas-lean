# Positive scaling normalizes a triangular circuit polynomial

Let $\alpha_0=(0,0),\alpha_1,\alpha_2$ be the three noncollinear vertices of a triangle $\Delta$, with every vertex coordinate a nonnegative even integer. Let $y\in\mathbb Z^2$ lie strictly inside $\Delta$, with weights $\lambda_j>0$ for $0\le j\le2$ satisfying $\sum_{j=0}^2\lambda_j=1$ and $y=\sum_{j=0}^2\lambda_j\alpha_j$. Write $X^u=X_1^{u_1}X_2^{u_2}$ for a nonnegative integer exponent vector $u$. Let $f(X)=\sum_{j=0}^2 b_jX^{\alpha_j}+cX^y$, with $b_j>0$ for $0\le j\le2$ and $c\ne0$ real, so that $\Delta$ is its Newton polygon. Set $t=\lambda_0/b_0$ and $g=tf$. Then $g$ has constant coefficient $\lambda_0$, and its interior coefficient and circuit number are obtained from those of $f$ by the same positive scaling:

$$
c_g=tc,\qquad \Theta_g=t\Theta_f.
$$

Here $c_g$ is the coefficient at $y$ in $g$, $\Theta_f=\prod_{j=0}^2(b_j/\lambda_j)^{\lambda_j}$, and $\Theta_g$ is the same product with $tb_j$ in place of $b_j$.

## Depends on

- [Newton polygon](newton-polygon.md)
- [Interior of the Newton polygon](newton-polygon-interior.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Real power of a product](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/mul-rpow.md)

## Sources

- Sadik Iliman and Timo de Wolff, *Amoebas, nonnegative polynomials and sums of squares supported on circuits*, Research in the Mathematical Sciences 3 (2016), paper 9, doi:10.1186/s40687-016-0052-2; arXiv:1402.0462v3, equation (1.3), p. 2, and §3.2, p. 9.
