# Endpoint values on the form domain of a regular Sturm–Liouville operator

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with coefficients $p,q,r$ and boundary angles $\alpha,\beta\in[0,\pi)$, and let $Q$ be its [quadratic form](quadratic-form-and-form-domain.md) on the form domain $\mathcal Q(L)$. For every $\varepsilon>0$ there is $C_\varepsilon<\infty$, which depends only on $\varepsilon$, $a$, $b$, $p$ and $r$, such that

$$
|f(c)|^2\le\varepsilon\int_a^bp\,|f'|^2\,dx+C_\varepsilon\,\|f\|_r^2
\qquad\text{for all }f\in\mathcal Q(L)\text{ and }c\in\{a,b\}.
$$

Consequently there is $C<\infty$ with $Q(f)\ge-C\|f\|_r^2$ for every $f\in\mathcal Q(L)$; it is independent of the sign of $\cot\alpha$ and $\cot\beta$.

## Depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)

## Expansion

A good expansion proves the bound for the point $c$ from the fundamental theorem of calculus applied to $|f|^2$ on each piece of $f$, and then averages over the second endpoint of integration.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, §5.4, Problem 5.23, p. 166 (not read; unverified), for an estimate of this kind. The statement and its proof are derived here.
