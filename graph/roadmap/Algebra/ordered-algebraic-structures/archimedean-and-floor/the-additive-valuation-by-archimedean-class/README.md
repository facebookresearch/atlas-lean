# The additive valuation by Archimedean class

Let $R$ be a commutative ring with a translation-invariant linear order, $0<1$, and multiplication by each positive element strictly order-preserving. Write $[x]$ for the Archimedean class of $x$. The valuation order is $[x]\le[y]$ exactly when $|y|\le n|x|$ for some natural number $n$; equality means domination in both directions. The map $v(x)=[x]$ is an additive valuation: $v(0)=\top$, $v(1)=0$, $v(xy)=v(x)+v(y)$ and $v(x+y)\ge\min(v(x),v(y))$.

## Idea

Class addition records multiplication of sizes, not addition of ring elements. Cancellation in a sum can make it smaller in magnitude, which explains the inequality rather than equality for sums.

## Statements

- [The additive valuation by Archimedean class](statement.md) (`ArchimedeanClass.addValuation`)
