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

- [Sine-series solution of the rectangular Dirichlet problem](sine-mode-superposition.md)

## Expansion

Attach the identity $\sum_{n\ge1,\ n\text{ odd}}(4/n)\sin(nx)=\pi$ for $0<x<\pi$ used in Lebl, §4.9, Example 4.9.1, p. 261.

## Sources

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §4.9, Example 4.9.1 and Figure 4.25, p. 261.
