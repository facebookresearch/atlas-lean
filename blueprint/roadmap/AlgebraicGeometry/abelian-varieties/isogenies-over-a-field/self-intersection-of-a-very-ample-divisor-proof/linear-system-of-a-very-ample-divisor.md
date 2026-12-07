# The linear system of a very ample divisor on an abelian variety consists of its hyperplane sections

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) over a field $k$ and $D$ a
very ample divisor on $A$: the complete linear system of $D$ defines a closed immersion
$\varphi \colon A \hookrightarrow \mathbb{P}^n$. Then the effective divisors on $A$ linearly equivalent
to $D$ are exactly the hyperplane sections $H \cap A = \varphi^* H$ of $A$, for the hyperplanes $H$ of
$\mathbb{P}^n$, and no hyperplane contains $\varphi(A)$.

Milne's sentence adds "at least, it is once remove any fixed component". For a very ample $D$ there is
none: if $f_0, \ldots, f_n$ is a basis of the space of rational functions $f$ with $f = 0$ or
$\operatorname{div}(f) + D \ge 0$, and $\varphi = (f_0 : \ldots : f_n)$, the hyperplane
$a_0 X_0 + \ldots + a_n X_n = 0$ pulls back to $\operatorname{div}(a_0 f_0 + \ldots + a_n f_n) + D$,
every effective divisor linearly equivalent to $D$ is of this form, and, the $f_i$ being linearly
independent, no hyperplane contains $\varphi(A)$. No source cited here states this step.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, Version 2.0, March 16, 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the definition of a very ample divisor,
  p. 30 ("Let V be a nonsingular complete variety. A divisor D on V is very ample if the complete
  linear system it defines gives a closed immersion of V into ℙⁿ"), and the proof of Theorem 7.2, p. 33
  ("But we chose D to be very ample. Therefore it defines an embedding A ↪ ℙⁿ, some n, and the linear
  system containing D consists of all the hyperplane sections of A (at least, it is once remove any
  fixed component)").
