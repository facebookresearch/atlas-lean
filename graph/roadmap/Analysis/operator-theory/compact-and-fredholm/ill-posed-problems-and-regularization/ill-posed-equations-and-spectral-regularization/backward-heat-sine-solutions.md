# Sine solutions of the backward heat equation

Let $m$ be a positive integer. For $x\in\mathbb R$ and $t\ge 0$, set

$$
u_m(x,t)=e^{m^2t-m}\sin(mx).
$$

These functions solve the backward heat equation on the real line with the following initial values:

$$
\partial_t u_m(x,t)=-\partial_x^2 u_m(x,t)\quad(t>0),
\qquad u_m(x,0)=e^{-m}\sin(mx).
$$

## Depends on

- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md), restricted to real arguments
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Smoothness and analyticity of the real sine](../../../../calculus-in-normed-spaces/smooth-maps/smoothness-of-the-real-sine.md)
- [Iterated derivatives of a left constant multiple](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivative-of-a-left-constant-multiple.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), over the reals for the time derivative
- [Second derivative of a Dirichlet sine eigenfunction](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md), with the spatial argument rescaled
- [Iterated derivatives under dilation](../../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/iterated-derivatives-under-scalar-dilation.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md), restricted to real arguments

## Sources

- John K. Hunter, *Notes on Partial Differential Equations* (not read; unverified), UC Davis, revised June 18, 2014, §5.1.3, the backward equation immediately before Example 5.6 and the data and solution formulas in Example 5.6, p. 132.
- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto, snapshot of 7 June 2021 (preface, p. v), §§6.1.1 and 6.1.2(a), (6.1.5) and (6.1.6), pp. 209–210, for time reversal of finite-interval modes only, not for boundary conditions on the line.
