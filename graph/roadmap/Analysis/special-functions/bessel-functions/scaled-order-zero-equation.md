# Order-zero Bessel equation with a scaled argument

Fix $\lambda>0$. On $x>0$, the real solutions of

$$
x y''(x)+y'(x)+\lambda^2 x y(x)=0
$$

are exactly $y(x)=A J_0(\lambda x)+B Y_0(\lambda x)$ with real constants $A,B$. Here $J_0$ and $Y_0$ are the order-zero Bessel functions of the first and second kinds, respectively.

## Depends on

- [Bessel function of the first kind](bessel-j.md)
- [Bessel function of the second kind at integer order](integer-order-second-kind.md)

## Proof depends on

- [Bessel’s differential equation](bessel-differential-equation.md): the rescaled equation is Bessel’s equation of order zero.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): change the independent variable to $t=\lambda x$.
- [General solution of Bessel’s equation at integer order](real-solutions-at-an-integer-bessel-order.md): use order zero in the new variable.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.3.3, Example 7.3.4, p. 349 (positive parameter, rescaling and general solution).
