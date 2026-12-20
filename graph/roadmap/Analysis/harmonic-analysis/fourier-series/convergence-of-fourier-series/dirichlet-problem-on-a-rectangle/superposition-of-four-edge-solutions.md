# Superposition of four edge solutions on a rectangle

On a rectangle of width $a>0$ and height $b>0$, prescribe real boundary data separately on its four open edges. Use the pointwise boundary-value problem in [Dirichlet data on the open edges of a rectangle](one-edge-dirichlet-problem.md), with no corner values or boundary continuity required. For each edge $e$, let $u_e$ solve that problem with the given data on $e$ and zero data on the three other open edges. Then

$$
u(x,y)=\sum_{e}u_e(x,y)
$$

solves the Dirichlet problem with all four sets of boundary data.

## Depends on

- [Dirichlet data on the open edges of a rectangle](one-edge-dirichlet-problem.md)
- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Linear combinations of harmonic functions are harmonic](../../../../potential-theory/harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md)

## Sources

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §4.9, reduction to data on one edge before (4.20), p. 259, and the paragraph following Figure 4.25, p. 261.
