# Torsion of a finite abelian group with prescribed counts

Let $n \ge 1$ and $r \ge 0$ be integers and $H$ a finite abelian group such that the subgroup $H[m] =
\{h \in H : m h = 0\}$ has order $m^r$ for every positive divisor $m$ of $n$. Then $H[n]$ is a free
$\mathbb{Z}/n\mathbb{Z}$-module of rank $r$: $H[n] \cong (\mathbb{Z}/n\mathbb{Z})^r$.

By the structure theorem for finite abelian groups, $H[n] \cong \bigoplus_{i=1}^{s} \mathbb{Z}/d_i
\mathbb{Z}$ with each $d_i > 1$ dividing $n$, and then $|H[m]| = \prod_i \gcd(m, d_i)$ for every $m$
dividing $n$. For a prime $p$ dividing $n$, $|H[p]| = p^{\#\{i : p \mid d_i\}} = p^r$, so exactly $r$
of the $d_i$ are divisible by $p$; comparing $|H[p^j]|$ with $p^{jr}$ for the powers $p^j$ dividing $n$
shows that each of these $r$ summands has $p$-part $\mathbb{Z}/p^{v_p(n)}\mathbb{Z}$, and the
$p$-primary part of $H[n]$ is $(\mathbb{Z}/p^{v_p(n)}\mathbb{Z})^r$. Taking all primes dividing $n$
gives $H[n] \cong (\mathbb{Z}/n\mathbb{Z})^r$.

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 7.3, p. 34 ("easy exercise
  using the structure theorem for finite abelian groups").
