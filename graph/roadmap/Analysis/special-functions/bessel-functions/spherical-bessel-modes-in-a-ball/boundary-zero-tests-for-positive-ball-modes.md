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

## Expansion

Attach a justification that the separated product extends regularly through the center for the roots listed in (8.1.21)–(8.1.22) (§8.1.4, p. 274); the root list is stated there, not this extension argument.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=284), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.1.4, (8.1.17)–(8.1.22), pp. 273–274, in particular the zero conditions and squared-root expressions following (8.1.20); §7.1.1, Theorem 7.1.2(i) and Remark 7.1.1, p. 250, for the homogeneous Neumann constant. The passage lists the admissible values; it does not give a separate center-extension proof for the converse.
