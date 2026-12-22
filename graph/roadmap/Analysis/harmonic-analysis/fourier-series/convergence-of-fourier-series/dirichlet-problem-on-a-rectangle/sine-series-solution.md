# Sine-series solution of the rectangular Dirichlet problem

Let $a,b>0$ be the width and height of the rectangle and set $k_n=n\pi/a$ for $n\ge1$. Suppose a sequence of real numbers $(c_n)_{n\ge1}$ represents the bottom-edge data $f:(0,a)\to\mathbb R$ in the sense that

$$
f(x)=\sum_{n=1}^{\infty}c_n\sin(k_nx)\qquad(0<x<a).
$$

Under the pointwise edge-value convention (no continuity up to an edge is claimed), a solution of $u_{xx}+u_{yy}=0$ in the rectangle, with value $f$ on the bottom and zero on the other three open edges, is

$$
u(x,y)=\sum_{n=1}^{\infty} c_n\sin(k_n x)\,
                \frac{\sinh(k_n(b-y))}{\sinh(k_n b)}.
$$

## Depends on

- [Dirichlet data on the open edges of a rectangle](one-edge-dirichlet-problem.md)
- [Laplacian](../../../../../Biology/pattern-formation/chemotaxis-aggregation-and-swarming/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/laplacian.md)
- [A normalized sine mode for the rectangular Dirichlet problem](normalized-dirichlet-sine-mode.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Linear combinations of harmonic functions are harmonic](../../../../potential-theory/harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md)

## Expansion

Attach the result justifying passage from the finite harmonic sums to the interior series in Lebl, §4.9, p. 260.

## Sources

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §4.9, Eqs. (4.20)–(4.24) and the series following (4.25), pp. 259–260.
