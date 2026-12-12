# A separated harmonic mode on a rectangle

Fix a width $a>0$, a height $b>0$ and a positive integer $n$. Write $k=n\pi/a$. For the bottom-edge value $f(x)=\sin(kx)$, the function

$$
u_n(x,y)=\sin(kx)\,\frac{\sinh(k(b-y))}{\sinh(kb)}
$$

is harmonic on $(0,a)\times(0,b)$, vanishes on the two vertical sides and the top, and equals $f$ on the bottom. Here $\sinh s=(e^s-e^{-s})/2$.

## Depends on

- [Dirichlet data on one edge of a rectangle](one-edge-dirichlet-problem.md)
- [Is Harmonic On](../../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Sine basis functions on $(0, 1)$](../../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Proof depends on

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../../../ordinary-differential-equations/dirichlet-eigenvalues-eq-nat-sq.md)

## Expansion

Attach the classification of the horizontal Dirichlet eigenspaces on $(0,a)$, the general hyperbolic solution of $Y''=k^2Y$, and the subtraction formula for $\sinh$ used in Lebl, §4.9, p. 260.

## Sources

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §4.9, Eqs. (4.20)–(4.25) and the normalized product immediately after (4.25), pp. 259–260.
- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §0.2.4, p. 14, exponential definitions of the hyperbolic functions.
