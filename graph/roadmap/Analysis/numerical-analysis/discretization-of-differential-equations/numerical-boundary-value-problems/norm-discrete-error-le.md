# Discrete stability estimate

Let $E$ and $F$ be real normed spaces, let $L : E \to F$ be a
continuous linear equivalence (a linear bijection that is continuous with continuous inverse), let
$u \in E$ be a representative of the exact solution and let $f \in F$ be a right-hand side. Then

$$\|u - L^{-1} f\|_E \le \|L^{-1}\|_{\mathcal L(F, E)} \, \|L u - f\|_F,$$

where the error $u - L^{-1} f$ is measured in the norm of $E$ and the consistency residual
$L u - f$ in the norm of $F$. The estimate concerns a single discretization: no mesh and no limit
are involved.

## Sources

- [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations* (Ch. 2, §3, p. 13)](<https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>), Theorem 2.7, its first statement and its proof, for an invertible linear operator between normed vector spaces, finite-dimensional in the framework of p. 12; [B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, lecture 6 (p. 3)](<https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/c395389a94e1177997aa6364b24852d8_MIT18_336S09_lec6.pdf>), the bound of the error by the norm of the inverse difference operator times the norm of the local truncation error, under "Stability"; there the error is the computed values minus the exact ones, the negative of $u - L^{-1} f$, which has the same norm. The statement for a continuous linear equivalence of real normed spaces is derived here.
