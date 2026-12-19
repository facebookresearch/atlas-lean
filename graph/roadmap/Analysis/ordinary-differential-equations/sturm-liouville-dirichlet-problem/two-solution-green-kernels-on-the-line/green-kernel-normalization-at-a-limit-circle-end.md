# Normalizing the two Green-kernel solutions at a limit-circle endpoint

Let $\tau u=r^{-1}(-(pu')'+qu)$ on $I=(a,b)$, with $1/p,q,r$ real and locally integrable, $p,r>0$ almost everywhere. Use locally absolutely continuous representatives of $u$ and $u^{[1]}=pu'$ and the bilinear bracket $W_x(f,g)=fg^{[1]}-f^{[1]}g$. Suppose $a$ is limit circle: all solutions at every energy lie in $L^2(r\,dx)$ near $a$. At a real reference energy $\lambda_0$ choose real solutions $\theta_0,\phi_0$ with $W(\theta_0,\phi_0)=1$. Impose the separated condition $W_a(\phi_0,u)=0$ there and any separated self-adjoint condition needed at $b$.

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

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): $H$ is the separated self-adjoint realization in $L^2(I,r\,dx)$; the nonreal parameter is in its resolvent set.
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): local absolute continuity supplies the interior quasi-derivative traces used in the bilinear bracket. There is no complex conjugation in this bracket.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the local square integral at an endpoint uses the Sturm–Liouville measure $r(x)\,dx$.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for $h=\theta_0$ or $\phi_0$ the differential equations give $W_x(h,u)^\prime=(\lambda_0-z)rhu$ almost everywhere. The last expression is integrable near $a$ by the limit-circle assumption and Cauchy–Schwarz. The bracket therefore has a finite endpoint limit.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): choose any interior-normalized fundamental pair $c_z,s_z$ with $W(c_z,s_z)=1$. At each interior point the two bracket coordinates are precisely the coordinates of the Cauchy vector in the reference frame of $\theta_0,\phi_0$ at that point. Both Cauchy frames have determinant one, so their change-of-basis matrix has determinant one. Taking the endpoint limits preserves this determinant. Thus $T_a$ is invertible; its inverse on the reference data of $h=\theta_0,\phi_0$ is explicitly $W_a(c_z,h)s_z-W_a(s_z,h)c_z$. In particular $W(\theta_z,\phi_z)=1$ and the left boundary solution is $\phi_z$.
- [Left branch of the Green kernel](kernel-of-le.md): if the first coordinate of $v_b$ were zero, it would satisfy the left condition as well. It would then be a nonzero eigenfunction of a self-adjoint operator at the nonreal energy $z$, which is impossible. Dividing by that first coordinate gives $\psi_z$ and the stated ratio. In the two-solution Green formula the denominator is $W(\psi_z,\phi_z)=1$, so there is no further sign or constant. The elementary branch page records only the product shape; the resolvent identification needs the endpoint theorem named below.

## Expansion

Attach the interior Cauchy fundamental pair for locally integrable Sturm–Liouville coefficients in Teschl, Theorem 9.1, (9.8)–(9.9), pp. 218–219, and the existence of the right endpoint solution and separated resolvent-kernel formula in Lemma 9.7, (9.27)–(9.28), pp. 224–225.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=250), AMS Graduate Studies in Mathematics 157 (2014), §9.3, Problem 9.11, (9.73)–(9.75), printed p. 238. The endpoint brackets, normalized basis and right solution are posed as an exercise in Problem 9.11. The interior Cauchy problem is Theorem 9.1, (9.8)–(9.9), pp. 218–219; the separated Green formula with denominator in right–left order is Lemma 9.7, (9.27)–(9.28), pp. 224–225.
