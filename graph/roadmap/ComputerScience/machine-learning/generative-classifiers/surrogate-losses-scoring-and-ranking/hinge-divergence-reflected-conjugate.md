# Reflected convex conjugate of the hinge divergence generator

**Lemma (Nguyen–Wainwright–Jordan, Section 2.1.1, p. 884).** Let $f(u)=-2\min\{u,1\}$ for $u\ge 0$ and $f(u)=+\infty$ for $u<0$. For $\beta\in\mathbb R$, define the reflected convex conjugate by $\Psi(\beta)=\sup_{u\ge 0}\bigl(-\beta u-f(u)\bigr)$. Then

$$
\Psi(\beta)=
\begin{cases}
+\infty,&\beta<0,\\
2-\beta,&0\le\beta\le 2,\\
0,&\beta>2.
\end{cases}
$$

## Depends on

- [Hinge and zero-one loss have proportional divergence generators](hinge-and-zero-one-divergence-generators.md)

## Sources

- X. Nguyen, M. J. Wainwright and M. I. Jordan, *On surrogate loss functions and f-divergences*, Annals of Statistics 37(2) (2009), Section 2, equation (8), p. 882, and the conjugate calculation in Section 2.1.1, p. 884. <https://doi.org/10.1214/08-AOS595>
