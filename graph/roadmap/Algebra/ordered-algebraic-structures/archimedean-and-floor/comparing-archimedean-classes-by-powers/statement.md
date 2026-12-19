# Comparing Archimedean classes by powers

In a linearly ordered abelian group written multiplicatively, let $a,b$ be elements and put $m(x)=\max(x,x^{-1})$. The Archimedean class records growth up to bounds by natural powers: two elements are equivalent when each magnitude is bounded by a natural power of the other. In Mathlib’s order on the classes, the class of $a$ is at most that of $b$ exactly when $m(b)\le m(a)^n$ for some natural number $n$.

Source: Mathlib, [`MulArchimedeanClass.mk_le_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Class.lean#L275 "MulArchimedeanClass.mk_le_mk").
