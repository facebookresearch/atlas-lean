# Analytic realization of Birkhoff–Trjitzinsky formal solutions

Let $d \ge 1$ and let $P_0,\ldots,P_d \in \mathbb{C}[n]$, with $P_0P_d \ne 0$. Choose $N$ so that $P_0(n)P_d(n) \ne 0$ for every integer $n \ge N$, and consider

$$
\sum_{i=0}^{d}P_i(n)u(n+i)=0
$$

on that tail. For each member

$$
\widehat u(n)=E(n)\sum_{j=0}^{m}(\log n)^j\sum_{s=0}^{\infty}c_{j,s}n^{-s/r},
\qquad
E(n)=(n!)^\kappa\omega^n\exp\!\bigl(Q(n^{1/r})\bigr)n^\alpha,
$$

of a formally linearly independent $d$-element Birkhoff–Trjitzinsky basis, there is an actual solution $u$ that it represents asymptotically: for every $k \ge 1$, there are bounded functions $A_{k,j}(n)$ such that

$$
E(n)^{-1}u(n)=\sum_{j=0}^{m}(\log n)^j\left(\sum_{s=0}^{k-1}c_{j,s}n^{-s/r}+n^{-k/r}A_{k,j}(n)\right)
$$

for all sufficiently large integers $n$. The $d$ represented solutions can be chosen to form a fundamental set, so every actual tail solution is their complex linear combination.

## Remarks

The source's claims beyond the statement above. Its Fundamental Theorem says: “Every equation $L_n(y)=0$ (or system), with coefficients of the kind specified in §1 and known in the complete neighborhood of infinity, is completely proper in each of the several quadrants associated with the equation (or system)” (p. 69). It adds: “It is essential to note that given any particular equation the preceding sections give actual methods for construction of those solutions and of those periodic functions whose existence has been established in the Fundamental Theorem” (p. 72), and states that the proper sets of solutions in adjacent quadrants “are connected by proper periodic functions” (pp. 72–73).

## Expansion

Odlyzko records the unresolved concern: “The major objection to the use of the Birkhoff-Trjitzinsky results is that they may not be rigorous, since gaps are alleged to exist in the complicated proofs [211, 383]” (*Handbook of Combinatorics*, §9, p. 1138). Before this page becomes ready, check a precise theorem and locator that settle the polynomial-coefficient recurrence along the positive real axis—such as the analytic results in Immink's *Asymptotics of Analytic Difference Equations* (1984) or Braaksma, Faber, and Immink's “Summation of formal solutions of a class of linear difference equations” (2000)—and align the statement and hypotheses with that result.

## Depends on

- [Birkhoff–Trjitzinsky formal asymptotic basis](birkhoff-trjitzinsky-formal-basis.md)

## Proof depends on

- [Birkhoff–Trjitzinsky formal asymptotic basis](birkhoff-trjitzinsky-formal-basis.md)

## Sources

- G. D. Birkhoff and W. J. Trjitzinsky, "Analytic theory of singular difference equations," *Acta Mathematica* 60 (1933), 1–89, §9, Fundamental Theorem, pp. 69–73, <https://doi.org/10.1007/BF02398269>.
- J. Wimp and D. Zeilberger, "Resurrecting the asymptotics of linear recurrences," *Journal of Mathematical Analysis and Applications* 111 (1985), 162–176, §2, Definition 2 and Theorem 1, pp. 166–168, <https://doi.org/10.1016/0022-247X(85)90209-4>.
- A. M. Odlyzko, "Asymptotic enumeration methods," in *Handbook of Combinatorics*, vol. 2 (1995), 1063–1229, §9, p. 1138, <https://www-users.cse.umn.edu/~odlyzko/doc/asymptotic.enum.pdf>.
