# Error order under uniform inverse stability

An eventual uniform inverse bound
transfers a big-O bound on the consistency residual norm to the solution error norm.
For example, a residual of order `O(h^p)` yields a solution error of the same order.

## Sources

- [B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, lecture 6 (p. 4)](<https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/c395389a94e1177997aa6364b24852d8_MIT18_336S09_lec6.pdf>), the statement that a local truncation error of order $h^P$ and stability give a global error of order $h^P$; [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations* (Ch. 2, §3, pp. 12–13)](<https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>), the consistency error and the stability constant. The statement along an arbitrary filter, for an arbitrary rate and with a bound that holds only eventually, is derived here.
