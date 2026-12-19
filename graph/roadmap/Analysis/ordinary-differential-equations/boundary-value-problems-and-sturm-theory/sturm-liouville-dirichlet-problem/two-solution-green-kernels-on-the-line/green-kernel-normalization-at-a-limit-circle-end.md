# Normalizing the two Green-kernel solutions at a limit-circle endpoint

Let $\tau u=r^{-1}(-(pu')'+qu)$ on $I=(a,b)$, with $1/p,q,r$ real and locally integrable, $p,r>0$ almost everywhere. Use locally absolutely continuous representatives of $u$ and $u^{[1]}=pu'$ and the bilinear bracket $W_x(f,g)=fg^{[1]}-f^{[1]}g$. Suppose $a$ is limit circle: all solutions at every energy lie in $L^2(r\,dx)$ near $a$. At a real reference energy $\lambda_0$ choose real solutions $\theta_0,\phi_0$ with $W(\theta_0,\phi_0)=1$. Impose the separated condition $W_a(\phi_0,u)=0$ there and any separated self-adjoint condition needed at $b$. Let $H$ be the resulting self-adjoint realization of $\tau$ in $L^2(I,r\,dx)$.

For any $z\notin\mathbb R$ the endpoint coordinates of a solution at energy $z$ are

$$
 T_a u=\bigl(-W_a(\phi_0,u),\ W_a(\theta_0,u)\bigr)^{\mathsf T},\qquad W_a=\lim_{x\downarrow a} W_x.
$$

Both limits exist and $T_a$ is an isomorphism from the two-dimensional solution space onto $\mathbb C^2$. Denote the inverse images of $(1,0)^{\mathsf T}$ and $(0,1)^{\mathsf T}$ by $\theta_z,\phi_z$. If $v_b$ is any nonzero solution square integrable near $b$ and satisfying the boundary condition there when one is required, then its first coordinate does not vanish. In particular the normalized right solution and the resolvent kernel of $H-zI$ (that is, the kernel of its inverse with respect to $r(y)\,dy$) are given by

$$
 M_b(z)=-\frac{W_a(\theta_0,v_b)}{W_a(\phi_0,v_b)},\quad
 \psi_z=\theta_z+M_b(z)\phi_z,\quad
 G(z,x,y)=\phi_z(\min(x,y))\psi_z(\max(x,y)).
$$

This normalization uses endpoint brackets, not ordinary initial values at a possibly singular endpoint.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Expansion

A good expansion links:

- The interior Cauchy problem and fundamental pair for locally integrable Sturm–Liouville coefficients (Teschl, Theorem 9.1, (9.8)–(9.9), pp. 218–219).
- The existence of the endpoint solutions and the separated resolvent-kernel formula (Teschl, Lemma 9.7, (9.27)–(9.28), pp. 224–225).
- A page defining a limit-circle endpoint (Teschl, §9.2, p. 223), with its square-integrability form (Theorem 9.9, p. 227).
- The Lagrange identity: the derivative of the bracket of two solutions at energies $\mu_1,\mu_2$ is $(\mu_1-\mu_2)\,r\,fg$.
- Every nonreal number lies in the resolvent set of a self-adjoint operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=250), AMS Graduate Studies in Mathematics 157 (2014), Chapter 9, for the definitions and conventions used here: the setting of locally integrable coefficients and the interior Cauchy problem, Theorem 9.1, (9.8)–(9.9), pp. 218–219; the limit circle case, defined in §9.2, p. 223, by a bracket condition, which Theorem 9.9 (Weyl alternative), p. 227, shows equivalent to the square-integrability form used above; the separated boundary conditions and the normalization of the resolvent kernel with respect to $r(y)\,dy$, with denominator in right–left order, Lemma 9.7, (9.27)–(9.28), pp. 224–225; and the endpoint-bracket setup of §9.3, Problem 9.11, (9.73)–(9.75), printed p. 238, where it is posed as an exercise. The main result is derived here.
