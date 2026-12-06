# Exponential stability of linear difference equations

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $A \in \mathbb{K}^{n \times n}$ with $n \ge 0$, and fix any norm $\|\cdot\|$ on the real vector space $\mathbb{K}^{n \times n}$. The following are equivalent:

1. every complex eigenvalue of $A$ has modulus less than $1$;
2. there are $M > 0$ and $0 \le r < 1$ with $\|A^k\| \le M r^k$ for every $k \ge 0$;
3. $A^k x \to 0$ as $k \to \infty$ for every $x \in \mathbb{K}^n$;
4. every solution of $\xi(k + 1) = A \xi(k)$ tends to $0$.

Moreover, condition 2 holds for one norm on $\mathbb{K}^{n \times n}$ if and only if it holds for every norm, and when condition 1 holds, every $r$ with $0 < r < 1$ that exceeds the modulus of every eigenvalue of $A$ admits an $M > 0$ with $\|A^k\| \le M r^k$ for every $k \ge 0$.

## Remarks

Sontag (Proposition C.5.1, part 2) proves that every solution of the real or complex difference equation $\xi(k + 1) = A \xi(k)$ tends to $0$ if and only if every eigenvalue of $A$ has modulus less than $1$, and (Definition C.5.2) calls such a matrix *convergent*, or discrete-time Hurwitz. His proof uses the Jordan form (Lemma A.3.2): for $k \ge n$, each entry of $A^k$ is a finite linear combination of terms $c\, k^i \lambda^k$ with $\lambda$ a nonzero eigenvalue of $A$ and $i < n$; conversely, an eigenvector of an eigenvalue of modulus at least $1$ gives a solution that does not tend to $0$. The exponential bound of condition 2, its independence of the norm and the admissible rates are refinements that Sontag does not state.

## Expansion

Proof prerequisites:

- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md): the entries of $A^k$ as combinations of $k^i \lambda^k$.

## Background

- [Exponential stability of linear differential equations](asymptotic-stability-linear-differential-equations.md): the continuous-time counterpart.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Appendix C.5: Proposition C.5.1, part 2, with its proof, and Definition C.5.2 (pp. 491–492); the description of the entries of $A^k$ refers to Lemma A.3.2 in Appendix A.3.
