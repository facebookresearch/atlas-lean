# Error order under uniform inverse stability

Let $l$ be a filter on an index type $\iota$.
For each $i \in \iota$ let $X_i$ and $Y_i$ be real normed spaces, which may depend on $i$, let
$L_i : X_i \to Y_i$ be a continuous linear equivalence, and let $u_i \in X_i$ and $f_i \in Y_i$;
let $r : \iota \to \mathbb R$ be a rate. Suppose that for some real constant $C \ge 0$ the operator
norms satisfy $\|L_i^{-1}\|_{\mathcal L(Y_i, X_i)} \le C$ for every $i$ in some member of $l$, and
that $\|L_i u_i - f_i\|_{Y_i} = O(r_i)$ along $l$. Then $\|u_i - L_i^{-1} f_i\|_{X_i} = O(r_i)$
along $l$. For example, with $l$ the limit $h \to 0$ and $r_h = h^p$, a consistency residual with
an $O(h^p)$ upper bound gives an error with an $O(h^p)$ upper bound. The conclusion is an upper
bound only: it gives no matching lower bound on the error, and it gives convergence of the error
to zero only for a rate that tends to zero.

## Sources

- [B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, lecture 6 (p. 4)](<https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/c395389a94e1177997aa6364b24852d8_MIT18_336S09_lec6.pdf>), the statement that a local truncation error of order $h^P$ and stability give a global error of order $h^P$; [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations* (Ch. 2, §3, pp. 12–13)](<https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>), the consistency error and the stability constant. The statement along an arbitrary filter, for an arbitrary rate and with a bound that holds only eventually, is derived here.
