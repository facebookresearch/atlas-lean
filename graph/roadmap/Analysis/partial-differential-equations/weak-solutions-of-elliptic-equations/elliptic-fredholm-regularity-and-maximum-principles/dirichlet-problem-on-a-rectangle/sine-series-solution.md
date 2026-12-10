# Sine-series solution of the rectangular Dirichlet problem

Let $a,b>0$ be the width and height of a rectangle. For each positive integer $n$ put $k_n=n\pi/a$. Suppose the bottom-edge data $f$ are represented throughout the open edge by their sine series:

$$
f(x)=\sum_{n=1}^{\infty} c_n\sin(k_n x)\quad (0<x<a),\qquad
c_n=\frac{2}{a}\int_0^a f(s)\sin(k_n s)\,ds.
$$

A solution of $u_{xx}+u_{yy}=0$ in the rectangle, with value $f$ on the bottom and zero on the other three open edges, is

$$
u(x,y)=\sum_{n=1}^{\infty} c_n\sin(k_n x)\,
                \frac{\sinh(k_n(b-y))}{\sinh(k_n b)}.
$$

## Depends on

- [Dirichlet data on one edge of a rectangle](one-edge-dirichlet-problem.md)
- [Sine basis functions on $(0, 1)$](../../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [A separated harmonic mode on a rectangle](separated-harmonic-mode.md)
- [Linear combinations of harmonic functions are harmonic](../../../../potential-theory/harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md)

## Expansion

Attach the half-range Fourier sine expansion of §4.4.2 (Theorem 4.4.1, p. 220) and the justification for passing from finite sums of harmonic modes to the interior series in §4.9 (p. 260).

## Sources

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §4.9, Eqs. (4.20)–(4.24) and the series following (4.25), pp. 259–260.
- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §4.4.2, Theorem 4.4.1, pp. 219–220, for the sine coefficient convention.
