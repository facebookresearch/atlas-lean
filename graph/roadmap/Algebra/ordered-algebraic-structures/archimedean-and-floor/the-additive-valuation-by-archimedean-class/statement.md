# The additive valuation by Archimedean class

Let $R$ be a commutative ring with a translation-invariant linear order, $0<1$, and multiplication by each positive element strictly order-preserving. Write $[x]$ for the Archimedean class of $x$. The valuation order is $[x]\le[y]$ exactly when $|y|\le n|x|$ for some natural number $n$; equality means domination in both directions. The map $v(x)=[x]$ is an additive valuation: $v(0)=\top$, $v(1)=0$, $v(xy)=v(x)+v(y)$ and $v(x+y)\ge\min(v(x),v(y))$.

Source: Mathlib, [ArchimedeanClass.addValuation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Archimedean.lean#L129 "ArchimedeanClass.addValuation").
