# General solution of Bessel’s equation at integer order

Let $n\in\mathbb Z$. The first-kind function $J_n$ and the second-kind function $Y_n$ are linearly independent solutions of Bessel’s equation of order $n$ on the positive real axis. Its real solutions are precisely the functions

$$
y(x)=A J_n(x)+B Y_n(x),\qquad A,B\in\mathbb R.
$$

## Depends on

- [Bessel’s differential equation](bessel-differential-equation.md)
- [Bessel function of the first kind](bessel-j.md)
- [Bessel function of the second kind at integer order](integer-order-second-kind.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Independent Bessel solutions of opposite noninteger orders](noninteger-order-solution-pair.md): for fixed $p\notin\mathbb Z$, both first-kind functions solve the order-$p$ equation.
- [Superposition for a homogeneous second-order equation](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/superposition-for-a-homogeneous-second-order-equation.md): at fixed noninteger order, the coefficients in the quotient defining $Y_n$ are constant in $x$. Use superposition again at order $n$ once both solution properties are established.
- [Wronskian of the integer-order Bessel pair](wronskian-of-the-integer-order-bessel-pair.md): the value at $x=1$ is $2/\pi$.
- [Testing independence of solutions at one point](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/independence-of-solutions-from-one-wronskian.md): apply the test at $1$ on the positive half-line to obtain independence at integer order.
- [Two independent solutions span a homogeneous second-order equation](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/two-independent-solutions-span-a-homogeneous-second-order-equation.md): after division by $x^2$, the coefficients $1/x$ and $1-n^2/x^2$ are continuous on $(0,\infty)$.

## Expansion

Prove that $J_n$ and the order limit defining $Y_n$ solve the integer-order equation on $x>0$. To use the noninteger equations, justify passage to the limit for the functions and their first two argument derivatives on compact subintervals away from zero. Pointwise convergence alone does not justify this step. Use the Wronskian rather than passing linear independence through the limit.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://github.com/jirilebl/diffyqs/releases/download/v6.11/diffyqs.pdf), ed. 6, version 6.11 (18 May 2026), §7.3.3, pp. 348–349, from the order-limit definition through the general solution at the top of p. 349. See also §2.1, Theorem 2.1.1, p. 79 (superposition), and Theorem 2.1.3, p. 81 (spanning).
- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, version 1.2.9 (15 December 2026), [§10.2, (10.2.1)–(10.2.4)](https://dlmf.nist.gov/10.2) for the equation and standard solutions, and [§10.5, (10.5.2)](https://dlmf.nist.gov/10.5.E2) for the Wronskian.
