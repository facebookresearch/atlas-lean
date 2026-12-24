# A normalized sine mode for the rectangular Dirichlet problem

Let the rectangle have width $a>0$ and height $b>0$. For a positive integer $n$, put $k=n\pi/a$ and set

$$
X_n(x)=\sin(kx),\qquad Y_n(y)=\frac{\sinh(k(b-y))}{\sinh(kb)}.
$$

Here $\sinh t=(e^t-e^{-t})/2$ for real $t$. The height factor is normalized by $Y_n(0)=1$ and satisfies $Y_n(b)=0$.

The product $u_n(x,y)=X_n(x)Y_n(y)$ solves the one-edge Dirichlet problem with bottom data $X_n$. It is harmonic on $(0,a)\times(0,b)$ and has the following values on the four open edges:

$$
\begin{aligned}
u_n(x,0)&=\sin(kx), & u_n(x,b)&=0 &&(0<x<a),\\
u_n(0,y)&=0, & u_n(a,y)&=0 &&(0<y<b).
\end{aligned}
$$

## Depends on

- [Dirichlet data on the open edges of a rectangle](one-edge-dirichlet-problem.md)
- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md) on real arguments
- [Complex hyperbolic sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md) on real arguments
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md) in the unit-interval normalization
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of the real hyperbolic sine](derivative-of-real-hyperbolic-sine.md)
- [Derivative of the real hyperbolic cosine](derivative-of-real-hyperbolic-cosine.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=259), ed. 6, version 6.12 (2026), §4.9, pp. 258–260, Laplace equation, (4.20)–(4.24), the factors around (4.25) and the product with its bottom value on p. 260; §0.2.4, p. 14, definition of $\sinh$.
