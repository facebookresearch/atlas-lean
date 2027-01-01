# Degree of the isogeny associated to a line bundle

**Theorem (Milne, Theorem 11.1(a)).** Let $A$ be an abelian variety of dimension $g$ over a field $k$, and let $L$ be a line bundle on $A$. Write $A^\vee$ for the dual abelian variety and $\varphi_L\colon A\to A^\vee$ for the homomorphism that sends a geometric point $a$ to the class of $t_a^*L\otimes L^{-1}$, where $t_a$ is translation by $a$. If $\varphi_L$ is an isogeny, then

$$
\deg(\varphi_L)=\chi(A,L)^2,\qquad
\chi(A,L)=\sum_{i=0}^{g}(-1)^i\dim_k H^i(A,L),
$$

where $H^i(A,L)$ is Zariski sheaf cohomology.

## Depends on

- [Dual abelian variety](../dual-abelian-variety.md), for $A^\vee$ and $\varphi_L$
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for isogeny degree

## Sources

- J. S. Milne, *Abelian Varieties*, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>, Chapter I, §11, Theorem 11.1(a), p. 54.
- G. van der Geer and B. Moonen, *Abelian Varieties*, <https://www.math.ru.nl/personal/bmoonen/BookAV/DualAV1.pdf>, Chapter VI, §3, p. 95, for the description of $\varphi_L$ on points.
