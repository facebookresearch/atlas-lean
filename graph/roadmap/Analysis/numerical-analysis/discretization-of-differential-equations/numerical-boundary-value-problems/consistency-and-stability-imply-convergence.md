# Consistency and stability imply convergence

Let $X_h$ and $Y_h$ be finite-dimensional normed vector spaces and $L_h : X_h \to Y_h$ an invertible linear operator (so $L_h^{-1}$ is bounded), and let $f_h \in Y_h$ and $U_h \in X_h$ (a representative of the exact solution in the discrete space). Let $u_h = L_h^{-1} f_h$. Then

$$\|U_h - u_h\|_{X_h} \le \|L_h^{-1}\|_{\mathcal L(Y_h, X_h)}\, \|L_h U_h - f_h\|_{Y_h} .$$

Consequently, for a family of such discretizations indexed by $h \to 0$: if it is *consistent*, $\|L_h U_h - f_h\|_{Y_h} \to 0$, and *stable*, $\sup_h \|L_h^{-1}\| < \infty$, then it is *convergent*, $\|U_h - u_h\|_{X_h} \to 0$; and, for a stable family, a consistency error of order $O(h^p)$ gives an error of order $O(h^p)$.

The proof is $U_h - u_h = L_h^{-1}(L_h U_h - f_h)$. Consistency is measured in the norm of $Y_h$ and convergence in that of $X_h$, and stability links the two; the choice of norms decides which statements can be proved. For the five-point Laplacian with maximum norms and $U_h$ the restriction of the exact solution, the stability constant is at most $1/8$.

## Depends on

## Proof depends on

## Related topics

- [Convergence of the five-point Laplacian](convergence-of-the-five-point-laplacian.md): the model instance.
- [Lax equivalence theorem](../finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/lax-equivalence-theorem.md): the counterpart for time-stepping schemes.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 3, the abstract framework (consistency error, stability constant $c_h = \|L_h^{-1}\|$) and Theorem 2.7, with the remark on the choice of norms. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 6, "Errors, Consistency, Stability" and the statement that a local truncation error of order $h^p$ and stability give a global error of order $h^p$. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec6/>
