# Critical point-interaction strengths determine a Robin interval problem

Fix a known finite interval $[a,b]$ and a known energy $E\in\mathbb R$. The unknown operator is $H=-d^2/dx^2+V$ on $L^2(a,b)$, with $V\in C([a,b],\mathbb R)$ and finite real Robin coefficients

$$
 f'(a)=\alpha f(a),\qquad f'(b)=-\beta f(b).
$$

Assume $E$ is strictly below the lowest eigenvalue of $H$. At an interior point $x$, apply an attractive point interaction of strength $s\ge0$: subtract $s|f(x)|^2$ from the quadratic form of $H$. Let $s_*(x)$ be the strength at which the lowest eigenvalue reaches $E$. There is exactly one such strength. Below it the lowest eigenvalue is strictly above $E$; above it the lowest eigenvalue is strictly below $E$. At equality the eigenvalue is simple.

The exact range of reciprocal scans $g(x)=1/s_*(x)$ is **all restrictions to $(a,b)$ of strictly positive real $C^2[a,b]$ functions**, with no additional endpoint compatibility conditions. Given $g$, including its unique extension and one-sided endpoint derivatives, the recovered coefficients are

$$
 V(x)=E+\frac{2g(x)g''(x)-g'(x)^2+1}{4g(x)^2},\qquad
 \alpha=\frac{g'(a)+1}{2g(a)},\qquad \beta=\frac{1-g'(b)}{2g(b)}.
$$

The scan also determines the entire integral kernel of $(H-E)^{-1}$ with respect to ordinary Lebesgue measure:

$$
 G_E(y,z)=\sqrt{g(y)g(z)}\exp\!\left(-\frac12\left|\int_y^z\frac{dt}{g(t)}\right|\right).
$$

In particular the two endpoint coefficients are labeled by their positions, not just determined as an unordered pair.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../regular-sturm-liouville-spectral-theory/separated-boundary-operator.md) gives the classical $C^2$ problem on continuous functions, with $p=r=1$, $q=V$ and boundary angles $\theta_a,\theta_b\in(0,\pi)$ chosen so that $\cot\theta_a=\alpha$ and $\cot\theta_b=-\beta$. Take the operator closure in $L^2(a,b)$ to obtain $H$.
- [Quadratic form and form domain of a regular Sturm–Liouville operator](../regular-sturm-liouville-spectral-theory/quadratic-form-and-form-domain.md) gives the form on piecewise $C^1$ functions. Close it on $H^1(a,b)$ to obtain the form of $H$, from which the point interaction subtracts $s|f(x)|^2$.
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](../regular-sturm-liouville-spectral-theory/lowest-eigenvalue-minimum.md) gives the lowest eigenvalue of $H$ that $E$ lies below.
- [Green kernel of the regular Sturm–Liouville resolvent](../regular-sturm-liouville-spectral-theory/green-kernel-resolvent.md) gives, for continuous inputs, the integral kernel $G_E$ of $(H-E)^{-1}$, at $z=E$ with weight $r=1$. Extend this resolvent to $L^2(a,b)$ by density.
- [Continuous derivatives up to the boundary](../../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md) gives $C^2[a,b]$, with one-sided derivatives at the endpoints.
- [Left branch of the Green kernel](kernel-of-le.md) gives the two-solution form $C(z)u(y)$ of a kernel for $y\le z$.

## Proof depends on

- [Weak lower semicontinuity of norm lower semicontinuous convex functions](../../../../hilbert-spaces/weak-lower-semicontinuity-and-minimization/weak-lower-semicontinuity-of-convex-functions.md)
- [Diagonal value of a two-solution Green kernel](kernel-self.md)
- [Derivative jump of the Green kernel at the diagonal](deriv-within-kernel-jump.md)
- [Right branch of the Green kernel](kernel-of-lt.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- a page defining the attractive point interaction at an interior point as the form $q(f)-s|f(x)|^2$ on $H^1(a,b)$, proving it is closed and bounded below; shift it by a multiple of the squared norm to make it nonnegative, apply the [representation of a closed form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md), then subtract the same multiple of the identity from the resulting operator;
- a page for the bound $|f(t)|^2\le\|f\|_2^2/(b-a)+2\|f\|_2\|f'\|_2$ on $H^1(a,b)$;
- a page for the existence of a minimizer of the Rayleigh quotient of this form, and for the minimum being its lowest eigenvalue;
- a page for the positivity of the endpoint solutions $u,w$ of $f''=(V-E)f$ (normalized by $u(a)=w(b)=1$) and of their Wronskian when $E$ lies below the lowest eigenvalue;
- a page for the evaluation identity $q_E(G_E(\cdot,x),f)=f(x)$ on $H^1(a,b)$, where $q_E$ is the quadratic form of $H-E$;
- a page for the ground-state identity of the Robin form after the substitution $f=uh$ with a positive solution $u$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.2, Lemma 9.7, (9.27)–(9.28), printed pp. 224–225, for the resolvent kernel built from the left and right endpoint solutions, the form of $G_E$ the page uses. The main result is derived here.
