# Constant data on one side of a square

On the square $(0,\pi)\times(0,\pi)$, prescribe the value $\pi$ along the bottom and zero along each of the other three open sides. With the same pointwise edge-value convention, an interior harmonic function with these assigned values is

$$
u(x,y)=\sum_{\substack{n\ge 1\\ n\ \mathrm{odd}}}
\frac{4\sin(nx)}{n}\,\frac{\sinh(n(\pi-y))}{\sinh(n\pi)}.
$$

## Depends on

- [Dirichlet data on the open edges of a rectangle](one-edge-dirichlet-problem.md)
- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [A normalized sine mode for the rectangular Dirichlet problem](normalized-dirichlet-sine-mode.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Odd-harmonic sine series for the constant $\pi$](../half-range-series/odd-sine-series-for-the-constant-pi.md): this is the required bottom-edge expansion at each $0<x<\pi$.
- [Sine-series solution of the rectangular Dirichlet problem](sine-mode-superposition.md): set $a=b=\pi$, so $k_n=n$. Use $c_n=4/n$ for odd $n$ and $c_n=0$ otherwise. This gives the displayed series and the assigned values on the four open sides.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://github.com/jirilebl/diffyqs/releases/download/v6.11/diffyqs.pdf), ed. 6, version 6.11 (18 May 2026), §4.9, the rectangular series after (4.25), p. 260, and Example 4.9.1 and Figure 4.25, p. 261.
