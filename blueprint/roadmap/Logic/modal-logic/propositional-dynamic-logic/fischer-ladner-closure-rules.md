# Closure rules for the Fischer–Ladner set of a PDL formula

For any PDL formula $\varphi$, $\operatorname{FL}(\varphi)$ is the least set of formulas
containing $\varphi$ and closed under the following rules:

- from $\theta \to \psi$, include both $\theta$ and $\psi$;
- from $[\alpha]\psi$, include $\psi$;
- from $[\alpha \cup \beta]\psi$, include both $[\alpha]\psi$ and $[\beta]\psi$;
- from $[\alpha;\beta]\psi$, include $[\alpha][\beta]\psi$;
- from $[\alpha^*]\psi$, include $[\alpha][\alpha^*]\psi$;
- from $[\theta?]\psi$, include $\theta$.

## Depends on

- [Fischer–Ladner closure for PDL](fischer-ladner-closure.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §6.1, pp. 191–194, clauses (a)–(i) and Lemmas 6.1–6.2 (closure; leastness follows by induction on the recursive clauses).
- A. Platzer, [*Theory of Dynamic Logic*](https://www.cs.cmu.edu/~fp/courses/15816-s10/lectures/25-DLtheo.pdf), 15-816 Lecture 25, April 27, 2010, Definition 1, pp. L25.1–L25.2, and Lemma 6(3), pp. L25.5–L25.6, in a diamond presentation.
