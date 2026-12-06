# Generalized Klein's inequality

Let $E$ be a finite-dimensional complex inner product
space, $A$ and $B$ self-adjoint operators on $E$, $S \subseteq \mathbb R$ a convex set that
contains the spectra of $A$ and $B$, and $f, f' : \mathbb R \to \mathbb R$ such that $f$ is convex
on $S$ and has derivative $f'(b)$ at every point $b$ of the spectrum of $B$. Then

$$\operatorname{Re}\operatorname{tr}\bigl(f'(B)(A-B)\bigr)
  \le \operatorname{Re}\operatorname{tr} f(A) - \operatorname{Re}\operatorname{tr} f(B),$$

where $f(A) = \sum_\lambda f(\lambda) P_\lambda$ for the spectral decomposition
$A = \sum_\lambda \lambda P_\lambda$, and likewise for $f(B)$ and $f'(B)$.

Nielsen and Chuang pose the problem for a convex function $f$ from the real numbers to the real
numbers; convexity of $f$ only on $S$, the derivative $f'$ only on the spectrum of $B$, and the
real parts of the traces are this statement's form.

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University Press, 2000, Problem 11.1 (p. 525 by the book's index); formalized by Axiomatic AI as `generalized_klein_inequality` in `AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167).
