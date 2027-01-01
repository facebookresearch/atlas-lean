# Tate-module criterion for descending a Néron–Severi class

**Theorem (Milne, Theorem 13.4).** Let $f\colon A\to B$ be an isogeny of abelian varieties over an algebraically closed field $k$, with degree invertible in $k$. Let $\lambda\in\operatorname{NS}(A)$, the group of line bundles modulo algebraic equivalence. Then $\lambda=f^*\lambda'$ for some $\lambda'\in\operatorname{NS}(B)$ if and only if, for each prime $\ell$ dividing $\deg f$, there is a skew-symmetric $\mathbb Z_\ell$-bilinear form $b_\ell\colon T_\ell B\times T_\ell B\to\mathbb Z_\ell(1)$ satisfying

$$
e_\ell^\lambda(x,y)=b_\ell\bigl(T_\ell(f)(x),T_\ell(f)(y)\bigr)
\qquad\text{for all }x,y\in T_\ell A.
$$

For an abelian variety $X$ over $k$, write $X[\ell^n](k)$ for the $\ell^n$-torsion subgroup of $X(k)$. The Tate module $T_\ell X=\varprojlim_n X[\ell^n](k)$ has transition maps given by multiplication by $\ell$, and $T_\ell(f)$ is induced by $f$. Write $\mu_m(k)$ for the group of $m$th roots of unity in $k$. The module $\mathbb Z_\ell(1)=\varprojlim_n\mu_{\ell^n}(k)$ uses the $\ell$-power transition maps.

To define the Weil pairing $e_\ell\colon T_\ell A\times T_\ell A^\vee\to\mathbb Z_\ell(1)$, take $m=\ell^n$, $a\in A[m](k)$, and $a'\in A^\vee[m](k)$. Represent $a'$ by a divisor $D$ on $A$ and choose nonzero rational functions $u,v$ with $mD=\operatorname{div}(u)$ and $[m]_A^*D=\operatorname{div}(v)$, where $[m]_A$ is multiplication by $m$ on $A$. Then $e_m(a,a')=v/(v\circ t_a)\in\mu_m(k)$, where $t_a$ is translation by $a$. The compatibility in Milne's Lemma 13.1 gives $e_\ell((a_n),(a'_n))=(e_{\ell^n}(a_n,a'_n))$ on compatible sequences.

For a line bundle $L$ representing $\lambda$, let $\varphi_L\colon A\to A^\vee$ be its associated homomorphism and set $e_\ell^\lambda(x,y)=e_\ell(x,T_\ell(\varphi_L)(y))$. The homomorphism $\varphi_L$, and hence the form $e_\ell^\lambda$, depends only on the class $\lambda\in\operatorname{NS}(A)$.

## Depends on

- [Dual abelian variety](../dual-abelian-variety.md), for $A^\vee$ and $\varphi_L$
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for isogenies and their degrees

## Sources

- J. S. Milne, *Abelian Varieties*, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>, Chapter I, §10 (Notes), p. 53, for the Tate module, and §13, pp. 57–58, for the pairings; Theorem 13.4, p. 59, for the descent criterion.
- G. van der Geer and B. Moonen, *Abelian Varieties*, <https://www.math.ru.nl/personal/bmoonen/BookAV/DualAV1.pdf>, Chapter VI, Remark (6.9), p. 91, for the Néron–Severi group.
