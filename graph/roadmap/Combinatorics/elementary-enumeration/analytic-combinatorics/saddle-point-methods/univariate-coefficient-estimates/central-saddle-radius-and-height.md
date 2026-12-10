# Large-power saddle radius and height near the mean

Let $B(z)=\sum_{j\ge0}b_jz^j$ have radius of convergence $R>1$, possibly infinite, with $b_j\ge0$, $b_0>0$ and $\gcd\{j:b_j>0\}=1$. Write $a(r)=rB'(r)/B(r)$ for its first Hayman auxiliary function on $0<r<R$. Its analytic mean and variance at $1$ are $\mu=a(1)$ and $v=B''(1)/B(1)+\mu-\mu^2>0$.

For integers $n\ge1$ and $N\ge0$, put $t=(N-n\mu)/\sqrt n$. Fix $K>0$ and restrict to $|t|\le K$. For all sufficiently large $n$, the saddle equation $a(r)=N/n$ has a unique solution $r_{n,N}\in(0,R)$. Its displacement satisfies

$$r_{n,N}=1+\frac{t}{v\sqrt n}+O_K(n^{-1}).$$

At this same radius, the height normalised using the **fixed** central slope $\mu$ satisfies

$$\frac{B(r_{n,N})}{B(1)\,r_{n,N}^{\mu}}=1+\frac{t^2}{2vn}+O_K(n^{-3/2}).$$

Both error bounds are uniform over the indicated integers $N$ as $n\to\infty$, for the fixed series $B$.

## Depends on

- [Hayman auxiliary function $A$](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-a.md)
- [Logarithmic mean and variance coefficients](../../limit-laws-for-combinatorial-parameters/gaussian-and-discrete-schemas/analytic-mean-and-variance.md)

## Proof depends on

- [Circle bound for coefficients of large powers](large-power-coefficient-bound.md)
- [Mean and variance of the Boltzmann size](boltzmann-size-moments.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md)

## Related statements

- [Gaussian central window for large-power coefficients](large-power-central-window.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). §VIII.8.1, (L1)–(L3), (83) and Proposition VIII.7, pp. 586–587; §VIII.8.3, Theorem VIII.9, (85)–(87), p. 592, and the two unnumbered expansions in its proof at the top of p. 593, with constant prefactor $A=1$.
