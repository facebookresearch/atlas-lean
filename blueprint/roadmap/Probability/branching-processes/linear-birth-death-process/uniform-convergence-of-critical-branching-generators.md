# Uniform convergence of the critical branching generators

Fix $\gamma>0$. On the population grid $E_N=\{k/N:k=0,1,\ldots\}$, a critical binary branching chain jumps from $z>0$ to $z+1/N$ and $z-1/N$ at rate $\gamma N^2 z/2$ each; $0$ has no jumps. For $f\in C_c^2(\mathbb R)$ its generator is

$$A_N f(z)=\frac{\gamma N^2 z}{2}\bigl(f(z+1/N)-2f(z)+f(z-1/N)\bigr),\qquad A_Nf(0)=0.$$

Put $Af(z)=\frac{\gamma}{2}z f''(z)$ for $z\ge 0$. For each such $f$,

$$\lim_{N\to\infty}\sup_{z\in E_N}|A_Nf(z)-Af(z)|=0,\qquad \sup_{N\ge1}\sup_{z\in E_N}|A_Nf(z)|<\infty.$$

## Proof

Write $h=1/N$. Apply Taylor's theorem at $z$ to $f(z+h)$ and $f(z-h)$. The linear terms cancel: the second difference divided by $h^2$ is the average of $f''(\xi_+)$ and $f''(\xi_-)$, where $z<\xi_+<z+h$ and $z-h<\xi_-<z$. Its absolute value is at most $\lVert f''\rVert_\infty$; it differs from $f''(z)$ by at most $\omega(h)=\sup_{|u-v|\le h}|f''(u)-f''(v)|$. Since $f''$ is continuous and compactly supported, $\omega(h)\to0$.

Choose $R>0$ with $\operatorname{supp} f\subset[-R,R]$. When $z>R+1$, both generators vanish, even if $N=1$. On $0\le z\le R+1$ the multiplier $\gamma z/2$ is at most $\gamma(R+1)/2$. Multiplying the two estimates by this constant proves the uniform bound and the uniform convergence. At $z=0$ the expressions are both zero; there is no jump to a negative state.

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md)

## Sources

- D. A. Dawson, [*Introductory Lectures on Stochastic Population Systems*](https://arxiv.org/pdf/1705.03781), §4.4.1, equation (4.50): at $m=0$, multiplying the grid generator by $\gamma/2$ gives rate $\gamma N^2z/2$ for each jump. In §4.3, equation (4.24) with $m=0$ and variance parameter $\gamma$ gives $Af(z)=\frac{\gamma}{2}z f''(z)$.
- D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), January 4, 2021, §5.1, equation (5.2), p. 89: the second-derivative remainder used here in both directions. No third or fourth derivative is needed.
