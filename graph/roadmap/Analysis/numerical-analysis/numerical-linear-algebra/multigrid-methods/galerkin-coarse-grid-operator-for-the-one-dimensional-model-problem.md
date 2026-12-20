# Galerkin coarse-grid operator for the one-dimensional model problem

Let $N \ge 4$ be even, $h = 1/N$, $H = 2h$, and let $A_h = h^{-2}\,\mathrm{tridiag}(-1, 2, -1)$ of size $N - 1$ and $A_H = H^{-2}\,\mathrm{tridiag}(-1, 2, -1)$ of size $N/2 - 1$ be the second-difference matrices of $-u''$ with zero boundary values on the fine and the coarse grid. Index the fine-grid unknowns by the nodes $ih$, $1 \le i \le N - 1$, and the coarse ones by $JH = 2Jh$, $1 \le J \le N/2 - 1$. Let $Q_H \in \mathbb{R}^{(N-1) \times (N/2-1)}$ be linear interpolation, $(Q_H e)_{2J} = e_J$ for $1 \le J \le N/2 - 1$ and $(Q_H e)_{2J+1} = \frac12(e_J + e_{J+1})$ for $0 \le J \le N/2 - 1$, with $e_0 = e_{N/2} = 0$, and let $P_H = \frac12 Q_H^{\mathsf T}$, the full-weighting restriction with weights $\frac14, \frac12, \frac14$. Then

$$P_H\, A_h\, Q_H = A_H .$$

So the Galerkin coarse-grid operator of the model problem is the same discretization on the coarse grid, the two-grid iteration built from these transfers is symmetric when the smoothers are $B_h$ and $B_h^{\mathsf T}$, and the construction can be repeated on every level of a multigrid hierarchy. The identity is checked on columns: $A_h$ applied to the interpolated $J$-th coarse unit vector, $(\dots, 0, \frac12, 1, \frac12, 0, \dots)$, is $h^{-2}(\dots, 0, -\frac12, 0, 1, 0, -\frac12, 0, \dots)$, and full weighting of that vector gives $H^{-2}(-1, 2, -1)$ at the coarse nodes $J - 1, J, J + 1$.

## Depends on

## Proof depends on

## Related topics

- [Two-grid iteration](two-grid-iteration.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 3, Section 3: the prolongation (3.9), the choice $P_H = \frac12 Q_H^{\mathsf T}$, and Algorithm 3.1, which forms $A_H = P_H A_h Q_H$. The notes print the identity with the product in the order $Q_H A_h P_H$, which does not have the coarse size; this page states the product in the order of Algorithm 3.1. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 11: linear interpolation $I$, full-weighting restriction $R = \frac12 I^{\mathsf T}$ and the Galerkin coarse-grid matrix $A_{2h} = R A_h I$ for $h = 1/8$. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec11/>
