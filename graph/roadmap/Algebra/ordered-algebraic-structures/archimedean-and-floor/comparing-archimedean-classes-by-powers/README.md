# Comparing Archimedean classes by powers

In a linearly ordered abelian group written multiplicatively, let $a,b$ be elements and put $m(x)=\max(x,x^{-1})$. The Archimedean class records growth up to bounds by natural powers: two elements are equivalent when each magnitude is bounded by a natural power of the other. In Mathlib’s order on the classes, the class of $a$ is at most that of $b$ exactly when $m(b)\le m(a)^n$ for some natural number $n$.

## Idea

The ordering of classes is reversed relative to growth: faster growth gives a smaller class.

## Statements

- [Comparing Archimedean classes by powers](statement.md) — `MulArchimedeanClass.mk_le_mk`.
