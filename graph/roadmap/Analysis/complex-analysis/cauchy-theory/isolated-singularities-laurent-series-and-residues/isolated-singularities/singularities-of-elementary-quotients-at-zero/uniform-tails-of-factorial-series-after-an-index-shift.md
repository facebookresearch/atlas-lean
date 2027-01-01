# Uniform tails of factorial series after an index shift

Let $m,N$ be nonnegative integers and $R\ge0$ real. The series $\sum_{n\ge0}z^n/(n+m)!$ converges absolutely and uniformly for $|z|\le R$. The maximum modulus of its tail starting at $N$ is attained at the real point $R$ and satisfies

$$
\max_{|z|\le R}\left|\sum_{n=N}^{\infty}\frac{z^n}{(n+m)!}\right|
=\sum_{n=N}^{\infty}\frac{R^n}{(n+m)!}
\le \frac{R^N e^R}{(N+m)!}.
$$

Use $R^0=1$ also at $R=0$.

## Depends on

- Absolute convergence means summability of the termwise moduli. Uniform convergence on the disc means that the supremum of the absolute error of the partial sums there tends to zero.
- The factorial is the product of the positive integers up to its argument, with $0!=1$.

## Proof depends on

- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [The Weierstrass bound for an indexed family](../../../../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md).
- For nonnegative integers $a,b$ one has $(a+b)!\ge a!b!$ by comparing the last $b$ factors with $1,\ldots,b$.
- The modulus of an absolutely convergent sum is at most the sum of the moduli.

## Expansion

Check the starting index in the exponential divided difference against the source. Write the tail index as $N+j$ and use the factorial inequality with $a=N+m$ and $b=j$. To see why the maximum is attained, compare the arguments of the terms at the positive real radius and handle the zero radius separately.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6, for the exponential divided difference. The uniform estimate for general shifts is derived here.
