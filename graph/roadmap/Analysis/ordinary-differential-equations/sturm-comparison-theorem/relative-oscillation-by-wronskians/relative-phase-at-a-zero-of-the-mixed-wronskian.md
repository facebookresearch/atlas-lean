# The mixed Wronskian vanishes exactly at alignment of the two boundary states

For two nonzero real solutions $u_0,u_1$ of regular Sturm–Liouville equations on a common interval, write $u_j=\rho_j\sin\theta_j$ and $p_j u_j^{\prime}=\rho_j\cos\theta_j$, with $\rho_j>0$ and continuous real phases. At each $x$,

$$W_x(u_0,u_1)=\rho_0(x)\rho_1(x)\sin(\theta_0(x)-\theta_1(x)).$$

Hence $W_x=0$ precisely when the phases agree modulo $\pi$. Equivalently, at $x$ both states satisfy the same real separated boundary condition: for some angle $\eta$, $\cos\eta\,u_j(x)-\sin\eta\,p_j(x)u_j^{\prime}(x)=0$ for both $j$. Neither equality of the states nor linear dependence of the solutions on the whole interval follows merely from this alignment for different equations.

## Depends on

- [Mixed Wronskian of two regular Sturm–Liouville solutions](mixed-wronskian-of-two-weighted-equations.md)
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/circles-and-conics/lune-of-hippocrates/det2.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): uniqueness for the first-order state system rules out a zero state for a nontrivial solution.
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/circles-and-conics/lune-of-hippocrates/det2.md): substitution of the two states in their determinant yields the sine difference in the order $\theta_0-\theta_1$. Nonzero radii give the zero criterion; proportional nonzero planar states lie on the same boundary line.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=182), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.5, p. 171, (5.96)–(5.97) and the following boundary-condition characterization; (5.81)–(5.83), pp. 166–167. The pinned real [sine subtraction law](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L609 "Real.sin_sub") and [sine zero criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L526 "Real.sin_eq_zero_iff") use this orientation.
