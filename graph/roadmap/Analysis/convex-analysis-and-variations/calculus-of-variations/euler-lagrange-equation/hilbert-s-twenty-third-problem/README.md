# Hilbert's twenty-third problem: further development of the calculus of variations

Hilbert's last problem is a programme: to develop further the methods of the calculus of variations. It has no single statement and no single answer. Hilbert illustrates it with a theorem of his own, the independence theorem: an integral $J^*$ built from the integrand $F$ and a slope function $p(x, y)$ is independent of the path exactly when $p$ is the slope function of a field of solutions of the Euler–Lagrange equation, and this gives Weierstrass's formula and a sufficient condition for a minimum.

Hilbert writes that he wishes "to close with a general problem, namely with the indication of a branch of mathematics repeatedly mentioned in this lecture", the calculus of variations, and adds "a short justification" of his remarks on it, which is the independence theorem for simple and for double integrals (Problem 23, pp. 472–478). The standard modern reading takes the problem as a call for the development of the subject. Its lines that the list itself names are the existence and the regularity of minimizers, in the twentieth and nineteenth problems.

## Idea

A curve that makes an integral $\int F(x, y, y')\, dx$ as small as possible satisfies the Euler–Lagrange equation. The converse is the hard part: when is a solution of that equation really a minimizer? Comparing it with nearby curves through the second variation is delicate, and it only compares with curves whose slopes are also close.

Weierstrass and Hilbert do it differently. Embed the solution $\bar{y}$ in a field: a family of solutions that covers a region, one through each point, with slope $p(x, y)$ at the point $(x, y)$. Hilbert's integral $J^*$ agrees with $J$ on the curves of the field, and it has the same value on all curves with the same endpoints. So for any competitor $y$ in the region, $J(y) - J(\bar{y}) = J(y) - J^*(y)$, and this difference is the integral of an explicit function $E$ that measures how far $F$, as a function of the slope, lies above its tangent line at the slope $p$. If $F$ is convex in the slope, then $E \ge 0$ and $\bar{y}$ is a minimizer among all curves in the region. The shortest path between two points of the plane is an instance: for $F = \sqrt{1 + y'^2}$ the lines of slope $p$ form a field, $E \ge 0$, and the segment is shortest.

## Statements

- [Hilbert's twenty-third problem](hilbert-s-twenty-third-problem.md)
- [Hilbert's invariant integral](hilbert-invariant-integral.md): the theorem with which Hilbert illustrates the problem

## Background

- [Hilbert's nineteenth problem: analyticity of solutions of regular variational problems](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/hilbert-s-nineteenth-problem/README.md): the regularity of minimizers
- [Hilbert's twentieth problem: the general problem of boundary values](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/hilbert-s-twentieth-problem/README.md): the existence of minimizers

## In Mathlib

- [Local minima on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/LocalExtr.lean#L53 "IsLocalMinOn")
- [Convex functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Function.lean#L54 "ConvexOn")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 23, pp. 472–478. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- G. Stampacchia, *Hilbert's twenty-third problem: extensions of the calculus of variations*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 611–628.
- M. Giaquinta and S. Hildebrandt, *Calculus of Variations I*, Grundlehren der mathematischen Wissenschaften, Springer, 2004.
