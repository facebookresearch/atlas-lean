# Centering a function on a finite type

Let $I$ be a finite type and $f:I\to G$ a function into an additive commutative group that is a module over the nonnegative rationals. The balance of $f$ subtracts the same uniform average from every value: at $i$ it is $f(i)-|I|^{-1}\mathbin{\cdot}\sum_{j\in I}f(j)$, where $|I|$ is the number of elements of $I$ and $0^{-1}=0$.

## Idea

Subtracting a constant preserves every difference $f(x)-f(y)$. Subtracting the average also makes the sum zero. These two properties determine the balance uniquely: any other function with the same differences differs from it by a constant, and its zero sum forces that constant to vanish on a nonempty domain. On the empty domain there is only one function.

## Statements

- [Centering a function on a finite type](statement.md) — `Fintype.balance`.
