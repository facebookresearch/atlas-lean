# A sine test on each nodal gap

Let $Q$ be real and continuous on $[0,1]$, and let $w$ be a nonzero real $C^2$ solution of $-w''+Qw=\Lambda w$ with real $\Lambda$ and complete zero list $0=y_0<\cdots<y_n=1$, $n\ge1$. On a gap $[c,d]=[y_j,y_{j+1}]$, write $\ell=d-c$ and $s(t)=\sin(\pi(t-c)/\ell)$. Then the denominator below is positive and

$$
\Lambda-\frac{\pi^2}{\ell^2}
=\frac{\int_c^d Q(t)|w(t)|s(t)\,dt}{\int_c^d |w(t)|s(t)\,dt}.
$$

In particular $\min Q\le\Lambda-\pi^2n^2\le\max Q$, with extrema taken over $[0,1]$.

## Depends on

- [Regular Sturm–Liouville equation](../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Sine basis functions on $[0, 1]$](../green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Integrate the derivative of the Wronskian with the rescaled sine. Use a shortest and a longest gap for the two global bounds.

## Sources

Derived here.
