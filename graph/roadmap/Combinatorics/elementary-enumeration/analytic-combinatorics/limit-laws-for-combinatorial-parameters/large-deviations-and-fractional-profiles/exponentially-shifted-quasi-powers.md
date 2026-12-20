# Exponentially shifted quasi-powers

Let $X_n$ take values in $\mathbb N_0$, with probability generating function $p_n(u)=\mathbb E[u^{X_n}]$. Fix $0<u_-<1<u_+$ and assume the PGF series converge on a common disc of radius greater than $u_+$. On a fixed complex neighbourhood of $[u_-,u_+]$, suppose the following approximation holds uniformly:

$$
p_n(u)=A(u)\exp(\beta_n L(u))\bigl(1+O(\kappa_n^{-1})\bigr),\qquad \beta_n,\kappa_n>0,\quad \beta_n,\kappa_n\to+\infty.
$$

Assume $A$ and $B$ are holomorphic there and positive on the real segment, with $A(1)=B(1)=1$. Let $L$ be a holomorphic logarithm of $B$, real on that segment. Set $J=[\log u_-,\log u_+]$ and $K(t)=L(e^t)$.

For $\lambda\in[u_-,u_+]$, let $X_{n,\lambda}$ be the exponentially shifted variable with $\mathbb P(X_{n,\lambda}=k)=\mathbb P(X_n=k)\lambda^k/p_n(\lambda)$, whose PGF is $p_{n,\lambda}(u)=p_n(\lambda u)/p_n(\lambda)$. Then, uniformly on some complex neighbourhood of $1$,

$$
p_{n,\lambda}(u)=\frac{A(\lambda u)}{A(\lambda)}\exp\bigl(\beta_n(L(\lambda u)-L(\lambda))\bigr)\bigl(1+O(\kappa_n^{-1})\bigr),
$$

and

$$
\mathbb E X_{n,\lambda}=\beta_n\,\frac{\lambda B'(\lambda)}{B(\lambda)}+O(1).
$$

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)

## Proof depends on

- [Interior-radius masses and PGF of the coefficient tilt](../../saddle-point-methods/univariate-coefficient-estimates/boltzmann-size-law.md)
- [Mean and variance under a quasi-power approximation](../gaussian-and-discrete-schemas/quasi-power-moments.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.10, proof of Theorem IX.15, the exponential family $X_{n,\lambda}$ with PGF $p_n(\lambda u)/p_n(\lambda)$, its quasi-power approximation (91) and the mean $\mathbb E(X_{n,\lambda})=x\beta_n+O(1)$ for $\lambda B'(\lambda)/B(\lambda)=x$, printed p. 701](https://ac.cs.princeton.edu/home/AC.pdf).
