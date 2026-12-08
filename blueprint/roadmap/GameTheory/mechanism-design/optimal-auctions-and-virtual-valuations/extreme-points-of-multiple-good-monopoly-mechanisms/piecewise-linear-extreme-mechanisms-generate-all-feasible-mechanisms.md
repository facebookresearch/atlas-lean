# Piecewise linear extreme mechanisms generate all feasible mechanisms

In [the monopolist's problem](feasible-mechanisms-of-the-multiple-good-monopolist.md), the feasible set $W$ is the closed convex hull of its piecewise linear extreme points, and the piecewise linear extreme points are norm dense in the set of extreme points of $W$.

## Proof sketch

Approximate any extreme point $\bar u$ uniformly by $v^n(x) = \max_{z \in I_n^N} [\nabla \bar u(z) \cdot x - \bar t(z)]$ over a grid $I_n = \{0, 1/n, \dots, 1\}$; each $v^n$ is a piecewise linear element of $W$, and a characterization of piecewise linear extreme points through faces of $W$ (Theorems 17–20) completes the argument.

## Depends on

- [Feasible mechanisms of the multiple-good monopolist](feasible-mechanisms-of-the-multiple-good-monopolist.md)

## Proof depends on

None.

## Sources

- Alejandro M. Manelli and Daniel R. Vincent, "Multidimensional mechanism design: Revenue maximization and the multiple-good monopoly", Journal of Economic Theory 137 (2007), 153–185, doi:10.1016/j.jet.2006.12.007, Section 6.1, Theorem 21 and Corollary 21.1 (pp. 173–174).
