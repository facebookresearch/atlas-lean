# Boundary zero tests for positive ball modes

Fix $a>0$ and an angular degree $\ell\ge0$. Call $\lambda>0$ Dirichlet-admissible (resp. Neumann-admissible) if some classical product mode $u=Tv$ satisfying the Dirichlet (resp. Neumann) wall condition has $-\Delta v=\lambda v$ and $v(x)=P(|x|)\,Y(x/|x|)$ for $0<|x|<a$, with $Y$ a nonzero spherical harmonic of degree $\ell$. The two wall conditions give the following tests:

- **Dirichlet:** $j_\ell(a\sqrt\lambda)=0$, so the Dirichlet-admissible values are $(z/a)^2$ for the positive roots $z$ of $j_\ell$.
- **Neumann:** $j_\ell'(a\sqrt\lambda)=0$, so the Neumann-admissible values are $(w/a)^2$ for the positive roots $w$ of $j_\ell'$.

The constant spatial Neumann mode has $\lambda=0$ and is separate from these positive-root tests.

## Depends on

- [Separated wave and wall data in a ball](separated-wave-and-wall-data-in-a-ball.md)
- [Angular modes of a fixed spherical degree](angular-modes-of-a-fixed-spherical-degree.md)
- [Regular spherical Bessel profile of integer order](regular-spherical-bessel-profile-of-integer-order.md)
- [Real square root](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Regular radial factor at positive separation constant](regular-radial-factor-at-positive-separation-constant.md): for a nonzero mode the angular factor is nonzero somewhere on the sphere, so the wall condition for all angles imposes the corresponding scalar radial condition.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the radial derivative contributes a factor $\sqrt\lambda$, which is nonzero for precisely the range under consideration.
- [Bessel function of the first kind](../bessel-j.md): the series of $J_{\ell+1/2}$.
- [Global sum of a regularized hypergeometric series](../../hypergeometric-functions/regularized-hypergeometric-series/has-sum-regularized-hgfun-of-card-le.md): convergence of this series at every argument.
- [Recurrence of the gamma function](../../gamma-function/gamma-function-recurrence.md): the ratio of successive coefficients.
- [The complex gamma function has no zeros away from its poles](../../gamma-function/gamma-function-no-zeros.md): the first coefficient.
- [Real power series differentiated term by term](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/differentiable-at-and-has-sum-real-deriv.md): the derivatives of the sum.
- [Regularity of a composite](../../../calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md): smoothness of the spatial factor at the center.
- [Second-order Leibniz rule](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-pderiv-mul.md): the Laplacian of the spatial factor.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=284), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.1.4, (8.1.17)–(8.1.22), pp. 273–274, in particular the zero conditions and squared-root expressions following (8.1.20); §7.1.1, Theorem 7.1.2(i) and Remark 7.1.1, p. 250, for the homogeneous Neumann constant. The passage lists the admissible values; it does not give a separate center-extension proof for the converse.
