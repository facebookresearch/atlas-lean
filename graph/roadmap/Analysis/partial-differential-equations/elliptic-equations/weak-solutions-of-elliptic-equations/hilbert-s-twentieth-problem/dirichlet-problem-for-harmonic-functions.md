# Solvability of the Dirichlet problem for harmonic functions

Let $n \ge 2$ and let $\Omega \subseteq \mathbb{R}^n$ be a bounded open set. The *Dirichlet problem* for $\Omega$ with boundary data $f$, a continuous real function on $\partial \Omega$, asks for a continuous function on $\overline{\Omega}$ that is harmonic in $\Omega$ and equal to $f$ on $\partial \Omega$. The Dirichlet problem for $\Omega$ is *solvable* if it has a solution for every continuous $f$.

A *barrier* for $\Omega$ at a point $\zeta \in \partial \Omega$ is a continuous real function $u$ on $\overline{\Omega}$ that is subharmonic in $\Omega$, with $u(\zeta) = 0$ and $u < 0$ on $\overline{\Omega} \setminus \{\zeta\}$.

**Theorem.**

1. The Dirichlet problem for $\Omega$ is solvable if and only if $\Omega$ has a barrier at each point of $\partial \Omega$.
2. $\Omega$ has a barrier at $\zeta \in \partial \Omega$ if $\zeta$ belongs to a closed ball contained in the complement of $\Omega$ (the external ball condition), and also if $\zeta$ is the vertex of a cone contained in the complement of $\Omega$ (the external cone condition).
3. In particular the Dirichlet problem is solvable for every bounded convex open set and for every bounded open set with boundary of class $C^2$.

When a solution exists it is the *Perron function* of $f$,

$$P_f(x) = \sup \{\, u(x) : u \in S_f \,\},$$

where $S_f$ is the family of continuous real functions on $\overline{\Omega}$ that are subharmonic in $\Omega$ and at most $f$ on $\partial \Omega$. For every bounded open $\Omega$ and continuous $f$ the function $P_f$ is harmonic in $\Omega$, and $P_f(x) \to f(\zeta)$ as $x \to \zeta$ within $\Omega$ at every $\zeta \in \partial \Omega$ at which $\Omega$ has a barrier.

The Dirichlet problem is not solvable for the punctured ball $\{ x \in \mathbb{R}^n : 0 < |x| < 1 \}$. For a disc in the plane the solution is the Poisson extension of the boundary values; see the [Dirichlet problem on a disc](../../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md).

A solution is unique, by the maximum principle; see [uniqueness for the Dirichlet problem](../../../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md).

## Proof depends on

- [Uniqueness for the Dirichlet problem for Poisson's equation](../../../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md)

## Expansion

This page is still to be broken down. A good expansion builds on the pages on [superharmonic functions](../../../../potential-theory/perron-method-and-harmonic-measure/is-superharmonic-on.md) and on the [upper Perron solution](../../../../potential-theory/perron-method-and-harmonic-measure/upper-perron-solution.md), an infimum over superharmonic functions, which are stated for subsets of $\mathbb{R}^n$, and on [subharmonic functions on the plane](../../../../potential-theory/subharmonic-functions/is-subharmonic.md). It has definition pages for the Perron family used here and for barriers, with the exact form of the external cone condition; a statement page that compares the Perron function of $f$ with the upper Perron solution of $f$; statement pages for the harmonicity of the Perron function and for its boundary behaviour at a point with a barrier; and then the criterion and the geometric conditions on pages of their own.

## Sources

- S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Graduate Texts in Mathematics 137, Springer, 2001, Chapter 11: the definitions of the Dirichlet problem, of the Perron family and of barriers; Theorems 11.6 and 11.7 (the Perron function), Theorem 11.10 (the criterion), 11.11 (external ball condition), Corollaries 11.12 and 11.13 (convex sets and $C^2$ boundaries), 11.16 (external cone condition); the remark on the punctured ball at the start of the chapter (read in the authors' version of 17 July 2020).
- O. Perron, *Eine neue Behandlung der ersten Randwertaufgabe für $\Delta u = 0$*, Math. Z. 18 (1923), 42–54.
- N. Wiener, *The Dirichlet problem*, J. Math. Phys. 3 (1924), 127–146.
- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 20, p. 470. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
