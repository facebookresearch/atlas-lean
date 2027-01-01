# Rounding factors in recursive summation

Let $N\ge2$ and $x_1,\ldots,x_N\in\mathbb R$. Start the running sum at $t_1=x_1$. Suppose that for each $k=2,\ldots,N$ the rounded addition gives $t_k=(t_{k-1}+x_k)(1+\delta_k)$ with $|\delta_k|\le u$, where $u>0$ is the unit roundoff and there is no overflow or underflow.

Then the final value is

$$t_N=(x_1+x_2)\prod_{k=2}^N(1+\delta_k)
+\sum_{j=3}^N x_j\prod_{k=j}^N(1+\delta_k).$$

For $N=2$ the sum over $j$ is empty.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. J. Higham, [*The accuracy of floating point summation*](https://nhigham.com/wp-content/uploads/2023/10/high93s.pdf), *SIAM Journal on Scientific Computing* 14 (1993), p. 784, (1.2) for the arithmetic and §2, (2.1)–(2.2) for the recurrence and its product expansion.
